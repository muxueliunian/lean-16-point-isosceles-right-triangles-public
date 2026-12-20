// 在仓库根目录运行 build/replay.exe [build/target] [data/exception9.txt]。
// 核查给定种子与阈值下的逐层扩展，九点例外清单的完备性另行研究。
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Int = std::int64_t;
using Point = std::pair<Int, Int>;
using Shape = std::vector<Point>;
using Layer = std::set<Shape>;
struct Row {
    int score;
    Shape points;
};
constexpr int threshold[] = {0, 0, 0, 1, 2, 3, 4, 5, 6, 17, 23, 30, 40, 51, 64, 79, 97};
// 只对文件中的原坐标再扩展一步。放大后的新点各坐标绝对值至多 6B，
// 两倍距离平方及规范化用的点积、行列式绝对值均不超过 576B²。
constexpr Int B = 10'000'000;

Int dist2(Point a, Point b) {
    Int x = a.first - b.first, y = a.second - b.second;
    return x*x + y*y;
}

bool triangle(Int u, Int v, Int w) {
    return (u == v && w == 2*u) || (v == w && u == 2*v) || (w == u && v == 2*w);
}

// 每个文件中的构型都从头重算三元组，并排除孤立点。
int recount(const Shape& p) {
    int count = 0, n = static_cast<int>(p.size());
    std::array<bool, 16> used{};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            for (int k = 0; k < j; ++k)
                if (triangle(dist2(p[i], p[j]), dist2(p[i], p[k]), dist2(p[j], p[k]))) {
                    used[i] = used[j] = used[k] = true;
                    ++count;
                }
    if (std::find(used.begin(), used.begin() + n, false) != used.begin() + n)
        return -1;
    return count;
}

std::vector<Row> read_rows(const std::string& path, int n, bool exceptions = false) {
    std::ifstream file(path);
    if (!file) throw std::runtime_error("cannot open " + path);
    std::vector<Row> rows;
    std::string line;
    while (std::getline(file, line)) {
        auto fail = [&](const std::string& why) {
            throw std::runtime_error(path + ":" + std::to_string(rows.size()+1) + " " + why);
        };
        std::istringstream input(line);
        Row row{17, {}};
        if (!exceptions && !(input >> row.score)) fail("invalid score");
        for (int i = 0; i < n; ++i) {
            Int x, y;
            if (!(input >> x >> y)) fail("invalid point");
            if (x < -B || x > B || y < -B || y > B) fail("coordinate outside safe range");
            if (i && !(row.points.back() < Point{x,y})) fail("duplicate or unsorted point");
            row.points.emplace_back(x, y);
        }
        input >> std::ws;
        if (!input.eof()) fail("unexpected field");
        if (row.score < threshold[n]) fail("below threshold");
        if (row.score != recount(row.points)) fail("wrong score or isolated point");
        rows.push_back(std::move(row));
    }
    if (file.bad()) throw std::runtime_error("read error in " + path);
    return rows;
}

// 把每个最短有向点对依次作为原点和横轴单位向量，允许镜像。
// 等比分母约去后保留完整整数坐标，取字典序最小的序列。
Shape canonical(const Shape& p) {
    Int shortest = dist2(p[0], p[1]);
    for (auto a : p)
        for (auto b : p)
            if (a < b) shortest = std::min(shortest, dist2(a, b));
    Shape best, trial(p.size());
    for (auto [x, y] : p) {
        for (auto [u, v] : p) {
            Int dx = u - x, dy = v - y;
            if (dx*dx + dy*dy != shortest) continue;
            Int divisor = shortest;
            for (std::size_t i = 0; i < p.size(); ++i) {
                Int a = p[i].first - x, b = p[i].second - y;
                Int s = dx*a + dy*b, t = dx*b - dy*a;
                trial[i] = {s, t};
                if (divisor != 1) divisor = std::gcd(std::gcd(divisor, s), t);
            }
            for (auto& [s, t] : trial) {
                s /= divisor;
                t /= divisor;
            }
            std::sort(trial.begin(), trial.end());
            if (best.empty() || trial < best) best = trial;
            for (auto& q : trial) q.second = -q.second;
            std::sort(trial.begin(), trial.end());
            if (trial < best) best = trial;
        }
    }
    return best;
}

// 直角顶点在 a 时取两个旋转方向。斜边为 ab 时逆时针补一点，
// 另一个方向由有向点对 ba 给出。所有坐标加倍以容纳半整数。
void expand(const Row& parent, int cutoff, Layer& children) {
    Shape base, candidates;
    for (auto [x, y] : parent.points) base.emplace_back(2*x, 2*y);
    const int n = static_cast<int>(base.size());
    candidates.reserve(3*n*(n-1));
    Int d[16][16]{};
    for (int i = 0; i < n; ++i) {
        auto [x, y] = base[i];
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            auto [u, v] = base[j];
            d[i][j] = dist2(base[i], base[j]);
            Int rx = y - v, ry = u - x;
            candidates.emplace_back(x + rx, y + ry);
            candidates.emplace_back(x - rx, y - ry);
            candidates.emplace_back((x + u + rx)/2, (y + v + ry)/2);
        }
    }
    std::sort(candidates.begin(), candidates.end());
    candidates.erase(std::unique(candidates.begin(), candidates.end()), candidates.end());
    for (auto c : candidates) {
        if (std::binary_search(base.begin(), base.end(), c)) continue;
        // 候选点的生成次数不参与计分。重新检查所有包含 c 的三元组。
        int score = parent.score;
        Int r[16];
        for (int i = 0; i < n; ++i) {
            r[i] = dist2(base[i], c);
            for (int j = 0; j < i; ++j)
                score += triangle(r[i], r[j], d[i][j]);
        }
        if (score >= cutoff) {
            base.push_back(c);
            children.insert(canonical(base));
            base.pop_back();
        }
    }
}

struct Missing : std::runtime_error {
    using std::runtime_error::runtime_error;
};

std::string display(const Shape& shape) {
    std::ostringstream out;
    for (auto [x, y] : shape) out << " (" << x << "," << y << ")";
    return out.str();
}

void compare(const Layer& generated, const std::vector<Row>& rows) {
    Layer observed;
    for (const auto& row : rows)
        if (!observed.insert(canonical(row.points)).second)
            throw std::runtime_error("duplicate similarity class" + display(row.points));
    auto [g, o] = std::mismatch(generated.begin(), generated.end(), observed.begin(), observed.end());
    if (g != generated.end() && (o == observed.end() || *g < *o))
        throw Missing("missing class" + display(*g));
    if (o != observed.end()) throw std::runtime_error("unexpected class" + display(*o));
}
} // namespace

int main(int argc, char** argv) {
    if (argc > 3) {
        std::cerr << "usage: replay [directory] [exception9.txt]\n";
        return 2;
    }
    const std::string dir = argc > 1 ? argv[1] : "build/target";
    const std::string extra = argc > 2 ? argv[2] : "data/exception9.txt";
    int n = 3;
    try {
        std::vector<Row> previous;
        for (; n <= 16; ++n) {
            Layer generated;
            if (n == 3) generated.insert(canonical({{0,0}, {0,1}, {1,0}}));
            for (const auto& row : previous) expand(row, threshold[n], generated);
            if (n == 9) {
                auto exceptions = read_rows(extra, 9, true);
                if (exceptions.size() != 14) throw std::runtime_error("expected 14 exceptions");
                for (const auto& row : exceptions)
                    if (!generated.insert(canonical(row.points)).second)
                        throw std::runtime_error("duplicate or extendible exception");
            }
            auto rows = read_rows(dir + "/" + std::to_string(n) + ".txt", n);
            compare(generated, rows);
            if (n == 4) {
                auto damaged = rows;
                damaged.pop_back();
                try {
                    compare(generated, damaged);
                    throw std::runtime_error("undetected deletion");
                } catch (const Missing&) {
                    std::cout << "fault injection: missing row detected\n";
                }
            }
            int best = 0;
            for (const auto& row : rows) best = std::max(best, row.score);
            std::cout << "n=" << n << " cutoff=" << threshold[n] << " classes=" << rows.size()
                      << " max=" << best << " OK" << std::endl;
            previous = std::move(rows);
        }
    } catch (const std::exception& err) {
        std::cerr << "n=" << n << " FAILED: " << err.what() << '\n';
        return 1;
    }
}
