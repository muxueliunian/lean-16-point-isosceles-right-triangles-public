// Exact extension search for isosceles right triangles. C++20, GCC/Clang.
// Usage: search data/exception9.txt [paper|target] [directory for the layers]
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using I = int64_t;
struct P {
    I x, y;
    auto operator<=>(const P&) const = default;
    P operator+(P b) const { return {x+b.x,y+b.y}; }
    P operator-(P b) const { return {x-b.x,y-b.y}; }
    P twice() const { return {2*x,2*y}; }
    P turn() const { return {-y,x}; }
    I dot(P b) const { return x*b.x+y*b.y; }
    I norm() const { return dot(*this); }
};

struct Set {
    vector<P> p;
    int score;
};

void require(bool ok, const char* why) {
    if (!ok) throw runtime_error(why);
}

// Use the ordered endpoints of a diameter as a frame. Projection, optional
// reflection, then divide all coordinates by their common positive gcd.
// The last x-coordinate in this frame is the scaled squared diameter.
// No rounding and no digest: compare the entire list of normalized coordinates.
vector<P> canonical(const vector<P>& a) {
    I diameter = 0;
    for (P x:a) for (P y:a) diameter=max(diameter,(x-y).norm());
    require(diameter>0, "singleton");
    vector<P> best, trial(a.size());
    for (P x:a) for (P y:a) {
        P d=y-x;
        if (d.norm()!=diameter) continue;
        for (int sign:{1,-1}) {
            I g=diameter;
            for (size_t i=0;i<a.size();++i) {
                P v=a[i]-x;
                trial[i]={v.dot(d),sign*v.dot(d.turn())};
                if (g!=1) g=gcd(g,gcd(trial[i].x,trial[i].y));
            }
            if (g!=1) for (auto& v:trial) { v.x/=g; v.y/=g; }
            sort(trial.begin(),trial.end());
            if (best.empty() || trial<best) best=trial;
        }
    }
    return best;
}

// Independent recount by a single positive quarter turn per directed leg.
int recount(const vector<P>& a) {
    int score=0;
    for (P x:a) for (P y:a) if (x!=y)
        score+=binary_search(a.begin(),a.end(),x+(y-x).turn());
    return score;
}

void deduplicate(vector<Set>& v) {
    sort(v.begin(),v.end(),[](const Set& a,const Set& b){ return a.p<b.p; });
    v.erase(unique(v.begin(),v.end(),[](const Set& a,const Set& b){
        require(a.p!=b.p || a.score==b.score,"disagreement between parents");
        return a.p==b.p;
    }),v.end());
}

void extend(const Set& a,int goal,vector<Set>& out) {
    // If the parent coordinates have absolute value <= 10^8, all doubled
    // candidates have |coordinate| <= 6*10^8, and dot products fit in int64.
    // An out-of-range layer aborts instead of silently dropping a child.
    vector<P> base, c;
    base.reserve(a.p.size()+1);
    c.reserve(3*a.p.size()*(a.p.size()-1));
    for (P x:a.p) {
        require(max(abs(x.x),abs(x.y))<=100000000,"integer guard");
        base.push_back(x.twice());
    }
    for (P x:a.p) for (P y:a.p) if (x<y) {
        P r=(y-x).turn();
        for (P z:{r,P{-r.x,-r.y}}) {
            c.push_back((x+z).twice());
            c.push_back((y+z).twice());
            c.push_back(x+y+z);
        }
    }
    sort(c.begin(),c.end());
    for (size_t i=0,j;i<c.size();i=j) {
        j=i+1;
        while (j<c.size() && c[j]==c[i]) ++j;
        int score=a.score+int(j-i);
        if (score<goal || binary_search(base.begin(),base.end(),c[i])) continue;
        base.push_back(c[i]);
        out.push_back({canonical(base),score});
        base.pop_back();
    }
}

void add_exceptions(const string& filename, vector<Set>& out) {
    ifstream input(filename);
    for (int i=0;i<14;++i) {
        vector<P> a(9);
        for (auto& x:a) {
            require(bool(input>>x.x>>x.y),"missing nine-point input");
            require(-100<=x.x && x.x<=100 && -100<=x.y && x.y<=100,"exception input");
        }
        a=canonical(a);
        require(adjacent_find(a.begin(),a.end())==a.end() && recount(a)==17,"invalid exception");
        out.push_back({a,17});
    }
    string extra;
    require(!(input>>extra),"unexpected extra input");
}

int main(int argc,char** argv) try {
    require(argc>=2 && argc<=4,"search data/exception9.txt [paper|target] [existing output directory]");
    string mode=argc>=3?argv[2]:"target";
    require(mode=="target" || mode=="paper","invalid mode");
    // Cover 97 as well: ceil(97 * 13 / 16) = 79, ceil(79 * 12 / 15) = 64.
    int target[]={0,0,0,1,2,3,4,5,6,17,23,30,40,51,64,79,97};
    int paper[] ={0,0,0,1,2,3,4,5,6,17,23,31,41,53,67,83,101};
    int* bounds=mode=="target"?target:paper;
    vector<Set> current={{canonical({{0,0},{1,0},{0,1}}),1}};
    cout<<"n threshold classes maximum at_max max_abs_coord"<<endl;
    for (int n=3;n<=16;++n) {
        if (n>3) {
            vector<Set> next;
            for (const Set& a:current) extend(a,bounds[n],next);
            if (n==9) add_exceptions(argv[1],next);
            deduplicate(next);
            current.swap(next);
        }
        int maximum=0, equal=0;
        I limit=0;
        ofstream file;
        if (argc==4) {
            file.open(string(argv[3])+"/"+to_string(n)+".txt");
            require(file.good(),"output not open");
        }
        for (const auto& a:current) {
            require(recount(a.p)==a.score,"independent recount failed");
            if (a.score>maximum) { maximum=a.score; equal=0; }
            equal+=(a.score==maximum);
            for (P x:a.p) limit=max(limit,max(abs(x.x),abs(x.y)));
            if (argc==4) {
                file<<a.score;
                for (P v:a.p) file<<' '<<v.x<<' '<<v.y;
                file<<'\n';
            }
        }
        if (argc==4) { file.close(); require(file.good(),"output write failed"); }
        cout<<n<<' '<<bounds[n]<<' '<<current.size()<<' '<<maximum<<' '<<equal<<' '<<limit<<endl;
    }
    return 0;
} catch (const exception& e) {
    cerr<<"aborted: "<<e.what()<<endl;
    return 1;
}
