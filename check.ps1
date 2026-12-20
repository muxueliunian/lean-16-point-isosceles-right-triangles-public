#Requires -Version 7.0
param([switch]$LeanOnly,[switch]$SearchOnly,[switch]$Replay,[switch]$AuditOnly)

$ErrorActionPreference = 'Stop'
if ($LeanOnly -and $SearchOnly) { throw '两项选项互斥' }
if ($SearchOnly -and $Replay) { throw 'Replay 需要 Lean 环境，不能和 SearchOnly 同用' }
if ($AuditOnly -and ($LeanOnly -or $SearchOnly -or $Replay)) { throw 'AuditOnly 单独使用，只复查已有模块与根入口' }
$beforePath = $env:LEAN_PATH
$beforeThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot

function Assert-RunSuccess([string]$Name) {
    if ($LASTEXITCODE -ne 0) { throw "$Name 退出码为 $LASTEXITCODE" }
}

function Assert-LeanAxiomReport([string]$Commands, [string]$Report) {
    $requests = [regex]::Matches($Commands, '(?m)^#print axioms ([^\s]+)')
    $answers = [regex]::Matches($Report,
        "(?m)^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$")
    if ($requests.Count -eq 0 -or $answers.Count -ne $requests.Count) {
        throw "公理检查条数不符，要求 $($requests.Count) 项，实际 $($answers.Count) 项"
    }
    for ($i = 0; $i -lt $requests.Count; $i++) {
        $name = $requests[$i].Groups[1].Value
        $answer = $answers[$i]
        if ($name -cne $answer.Groups[1].Value) {
            throw "公理检查对象不符，应为 $name，收到 $($answer.Groups[1].Value)"
        }
        if ($answer.Groups[2].Success) {
            foreach ($entry in $answer.Groups[2].Value.Split(',')) {
                if ($entry.Trim() -cnotin @('propext','Classical.choice','Quot.sound')) {
                    throw "$name 使用了预期以外的公理 $entry"
                }
            }
        }
    }
    Write-Output "公理清单已核对 $($requests.Count) 项"
}

try {
    if (-not ($LeanOnly -or $AuditOnly)) {
        python -B src/oracle/triangles.py data/kurz16.json
        Assert-RunSuccess '见证检查'
        python -B -m unittest discover -s src/oracle -v
        Assert-RunSuccess '校验器测试'
        python -B src/exceptions.py
        Assert-RunSuccess '例外表'
        python -B src/critic.py
        Assert-RunSuccess '反例检查'
        New-Item -ItemType Directory -Force -Path build/target,build/paper | Out-Null
        g++ -O3 -std=c++20 -Wall -Wextra -Werror -ftrapv src/search.cpp -o build/search.exe
        Assert-RunSuccess '编译枚举器'
        g++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv src/oracle/replay.cpp -o build/replay.exe
        Assert-RunSuccess '编译复查器'
        & .\build\search.exe data/exception9.txt paper build/paper
        Assert-RunSuccess '论文参数'
        & .\build\search.exe data/exception9.txt target build/target
        Assert-RunSuccess '研究参数'
        & .\build\replay.exe build/target data/exception9.txt
        Assert-RunSuccess '独立回放'
        python -B src/classify9.py
        Assert-RunSuccess '九点例外重建'
        python -B src/check_layers.py
        Assert-RunSuccess '层数和最终构型'
        python -B src/check_paths.py
        Assert-RunSuccess '短路线、九点例外与删除路径'
        python -B src/small_cert.py
        Assert-RunSuccess '三至八点 Lean 证书数据'
        python -B src/small_cert.py --ten
        Assert-RunSuccess '三至十点 Lean 证书数据'
        python -B src/filter_layers.py
        Assert-RunSuccess '有条件的八点起步路径'
        python -B src/check_frames.py
        Assert-RunSuccess '两类锚点的整数重建与九至十点层逐项比较'
        python -B src/check_sources.py
        Assert-RunSuccess '普通路径与双锚框架重组'
        python -B src/check_prefix.py
        Assert-RunSuccess '七点前缀反例扫描'
        python -B src/check_exchange.py
        Assert-RunSuccess '共同锚点换删'
        python -B src/trail_proof.py --pilot --compare
        Assert-RunSuccess '五核新增七点代表的独立证书'
        python -B src/last_cert.py
        Assert-RunSuccess '十五点代表与终层扩展'
        python -B src/check_grid.py
        Assert-RunSuccess '卷积与分层补点覆盖对拍'
        python -B src/grid_proof.py 14 0 1085 --fault --compare
        Assert-RunSuccess '十四点层证书'
        python -B src/grid_proof.py 13 0 4075 --fault --reuse --parts --compare
        Assert-RunSuccess '十三点层证书'
        for ($start = 0; $start -lt 8360; $start += 512) {
            $take = [Math]::Min(512,8360 - $start)
            python -B src/grid_proof.py 12 $start $take --fault --reuse --block --compare
            Assert-RunSuccess "十二点分块 $start"
        }
        python -B src/join_layer.py 12 --compare
        Assert-RunSuccess '十二点分块连续性及合并模块'
        for ($start = 0; $start -lt 18542; $start += 512) {
            $take = [Math]::Min(512,18542 - $start)
            $mode = @()
            if ($start -ge 12288) { $mode = @('--fast') }
            python -B src/grid_proof.py 11 $start $take --reuse --fault --block --compare @mode
            Assert-RunSuccess "十一点分块 $start"
        }
        python -B src/join_layer.py 11 --compare
        Assert-RunSuccess '十一点分块连续性及合并模块'
        foreach ($layer in 10,9,8) {
            $rows = @{10=11733; 9=6473; 8=2734}[$layer]
            for ($start = 0; $start -lt $rows; $start += 512) {
                $take = [Math]::Min(512,$rows - $start)
                python -B src/grid_proof.py $layer $start $take --reuse --fault --block --fast --compare
                Assert-RunSuccess "$layer 点分块 $start"
            }
            python -B src/join_layer.py $layer --compare
            Assert-RunSuccess "$layer 点分块连续性及合并模块"
        }
        python -B src/trail_proof.py --dense --compare
        Assert-RunSuccess '三至七点普通路径及额外七点代表'
        python -B src/double_proof.py --dense --compare
        Assert-RunSuccess '五点核与六点核的双锚框架'
        python -B src/check_chain.py
        Assert-RunSuccess '三至十六点源码数据、变换和终层等号扩张'
        python -B src/eleven_cert.py --compare
        Assert-RunSuccess '十一点上界与等号证书'
    }
    if (-not $SearchOnly) {
        $shared = '..\lean\.lake\packages'
        $toolchain = (Get-Content -LiteralPath lean-toolchain -Raw).Trim()
        if ((Get-Content -LiteralPath "$shared\mathlib\lean-toolchain" -Raw).Trim() -ne $toolchain) {
            throw '共享 Mathlib 与本题工具链不一致'
        }
        if (-not (Test-Path -LiteralPath "$shared\mathlib\.lake\build\lib\lean\Mathlib\Data\Real\Basic.olean")) {
            throw '缺少已编译的共享 Mathlib'
        }
        New-Item -ItemType Directory -Force -Path build/lean/Triangles16 | Out-Null
        $packages = Get-ChildItem -Directory -LiteralPath $shared |
            ForEach-Object { "$($_.FullName)\.lake\build\lib\lean" } |
            Where-Object { Test-Path -LiteralPath $_ }
        $env:LEAN_PATH = (@("$PSScriptRoot\build\lean") + @($packages)) -join ';'
        $env:LEAN_NUM_THREADS = '2'
        $modules = @(
            'Statement','Parity','Witness','Rotation','Diagonals',
            'Incidence','Coloring','Mixed','Completions','Orbit','Pairing','Regular',
            'Deletion','Six','Bridge','Reduced','Twins','Extension','Coverage',
            'Similarity','Inverse','Catalogue','Bag','IntegerMap','IntegerSix','Increments',
            'Certificate','Sound','SmallCoverage','SmallData','SmallProof',
            'TenData','TenCheck','TenProof','DoubleDrop','EightStart','Filtered',
            'LastTest','LastData','LastCheck','LastBound','LastProof','Obstruction',
            'CoreFive','CoreCases','CommonAnchor','DoubleFrame','CoreList','Viable',
            'Frames','PinSeed','IntegerPin','SharedFrame','SeedList','Normalize',
            'Advance','FiniteRun','RunBlocks','TwoMore','Safe','Convolution','Digits',
            'GridCount','Trail','ElevenTarget','ElevenData','ElevenProof',
            'GridStep','GridFast','Wide','GridExtension','FourMore','SquareCorner','OuterMinimum',
            'Exchange','DenseSix','SevenPrefix','TrailBridge','DoubleCheck','Trail7Extra','Layer14','Layer13A','Layer13B','Layer13',
            'Layer12_0_512','Layer12_512_512','Layer12_1024_512','Layer12_1536_512',
            'Layer12_2048_512','Layer12_2560_512','Layer12_3072_512','Layer12_3584_512',
            'Layer12_4096_512','Layer12_4608_512','Layer12_5120_512','Layer12_5632_512',
            'Layer12_6144_512','Layer12_6656_512','Layer12_7168_512','Layer12_7680_512',
            'Layer12_8192_168','Layer12',
            'Layer11_0_512','Layer11_512_512','Layer11_1024_512',
            'Layer11_1536_512','Layer11_2048_512','Layer11_2560_512','Layer11_3072_512',
            'Layer11_3584_512','Layer11_4096_512','Layer11_4608_512','Layer11_5120_512',
            'Layer11_5632_512','Layer11_6144_512','Layer11_6656_512','Layer11_7168_512',
            'Layer11_7680_512','Layer11_8192_512','Layer11_8704_512','Layer11_9216_512',
            'Layer11_9728_512','Layer11_10240_512','Layer11_10752_512','Layer11_11264_512',
            'Layer11_11776_512','Layer11_12288_512','Layer11_12800_512','Layer11_13312_512',
            'Layer11_13824_512','Layer11_14336_512','Layer11_14848_512','Layer11_15360_512',
            'Layer11_15872_512','Layer11_16384_512','Layer11_16896_512','Layer11_17408_512',
            'Layer11_17920_512','Layer11_18432_110','Layer11',
            'Layer10_0_512','Layer10_512_512','Layer10_1024_512','Layer10_1536_512',
            'Layer10_2048_512','Layer10_2560_512',
            'Layer10_3072_512','Layer10_3584_512','Layer10_4096_512','Layer10_4608_512',
            'Layer10_5120_512','Layer10_5632_512','Layer10_6144_512','Layer10_6656_512',
            'Layer10_7168_512','Layer10_7680_512','Layer10_8192_512','Layer10_8704_512',
            'Layer10_9216_512','Layer10_9728_512','Layer10_10240_512','Layer10_10752_512',
            'Layer10_11264_469','Layer10',
            'Layer9_0_512','Layer9_512_512','Layer9_1024_512','Layer9_1536_512',
            'Layer9_2048_512','Layer9_2560_512',
            'Layer9_3072_512','Layer9_3584_512','Layer9_4096_512','Layer9_4608_512',
            'Layer9_5120_512','Layer9_5632_512','Layer9_6144_329','Layer9',
            'Layer8_0_512','Layer8_512_512','Layer8_1024_512','Layer8_1536_512',
            'Layer8_2048_512','Layer8_2560_174','Layer8',
            'Trail7_0_512','Trail7_512_512','Trail7_1024_512','Trail7_1536_299','Trail7',
            'Trail6_0_96','Trail6_96_96','Trail6_192_96','Trail6_288_96','Trail6_384_1',
            'TrailNormal','DoubleProof'
        )
        if ($AuditOnly) { Write-Output '复用已有的子模块编译结果，未从源码完整重编' }
        foreach ($part in $modules) {
            if ($AuditOnly) {
                if (-not (Test-Path -LiteralPath "build/lean/Triangles16/$part.olean")) {
                    throw "缺少 $part 的编译结果"
                }
                continue
            }
            Write-Output "Lean  $part"
            lean -o "build/lean/Triangles16/$part.olean" "Triangles16/$part.lean"
            Assert-RunSuccess $part
        }
        lean -o build/lean/Triangles16.olean Triangles16.lean
        Assert-RunSuccess '根模块'
        $commands = (Get-Content -Raw -LiteralPath src/Verify16.lean) + [Environment]::NewLine + @'
#print Triangles16.Conjecture
#check Triangles16.attainable_97
#print axioms Triangles16.attainable_97
#print axioms Triangles16.Parity.saturation
#print axioms Triangles16.Parity.no_diagonals
#print axioms Triangles16.apex_quarter
#print axioms Triangles16.two_apices
#print axioms Triangles16.exists_coloring
#print axioms Triangles16.Regular.child_bound
#print axioms Triangles16.single_side_bound
#print axioms Triangles16.no_pairing
#print axioms Triangles16.no_regular_twelve
#check Triangles16.high_pair_twelve
#print axioms Triangles16.high_pair_twelve
#check Triangles16.twelve_to_ten
#print axioms Triangles16.twelve_to_ten
#print axioms Triangles16.twin_bound
#print axioms Triangles16.reduced_drop
#print axioms Triangles16.codegree_le_six
#print axioms Triangles16.recover_vertex
#print axioms Triangles16.completion_triangle
#print Triangles16.Reached
#check Triangles16.coverage_16
#print axioms Triangles16.coverage_16
#print Triangles16.Upper
#print Triangles16.SearchBound
#check Triangles16.conjecture_of_layers
#print axioms Triangles16.conjecture_of_layers
#print axioms Triangles16.triangle_frame
#print axioms Triangles16.SimMap.complete_pair
#print axioms Triangles16.SimMap.score
#print Triangles16.CatalogueChecks
#check Triangles16.CatalogueChecks.conjecture
#print axioms Triangles16.CatalogueChecks.conjecture
#check Triangles16.CatalogueChecks.extremal
#print axioms Triangles16.CatalogueChecks.extremal
#print axioms Triangles16.Cert.six_nodup
#print axioms Triangles16.Cert.Transform.sound
#print axioms Triangles16.Cert.increment
#print axioms Triangles16.Cert.Bag.checked_build
#print axioms Triangles16.Cert.Fits.grow
#print axioms Triangles16.Cert.small_valid
#print axioms Triangles16.Cert.ten_valid
#check Triangles16.upper_four_to_eight
#print axioms Triangles16.upper_four_to_eight
#check Triangles16.upper_nine
#print axioms Triangles16.upper_nine
#check Triangles16.upper_ten
#print axioms Triangles16.upper_ten
#print axioms Triangles16.degree_after_drop_pair
#print axioms Triangles16.reduced_drop_twice
#print axioms Triangles16.ten_of_eight
#print Triangles16.FilteredChecks
#check Triangles16.FilteredChecks.conjecture
#print axioms Triangles16.FilteredChecks.conjecture
#check Triangles16.Cert.filtered_of_valid
#print axioms Triangles16.Cert.filtered_of_valid
#print Triangles16.TwoSteps
#print Triangles16.TwinCases
#print axioms Triangles16.obstruction
#print Triangles16.Listed15
#print axioms Triangles16.Cert.last_checked
#print axioms Triangles16.Cert.old_degree
#print axioms Triangles16.Cert.last_bound
#check Triangles16.upper_of_listed_deletion
#print axioms Triangles16.upper_of_listed_deletion
#check Triangles16.conjecture_of_fifteen
#print axioms Triangles16.conjecture_of_fifteen
#check Triangles16.classify_of_listed_deletion
#print axioms Triangles16.classify_of_listed_deletion
#print axioms Triangles16.both_of_fifteen
#print axioms Triangles16.generated_five
#print axioms Triangles16.maximal_core_eight
#print axioms Triangles16.core_cases
#print axioms Triangles16.generated_sixteen_eight
#print axioms Triangles16.common_anchor
#print axioms Triangles16.Frame.pin
#print axioms Triangles16.Frame.seed_cases
#print axioms Triangles16.Cert.core_counts
#print axioms Triangles16.Cert.ordinary_list
#print axioms Triangles16.Cert.core_list
#print axioms Triangles16.Cert.double_cover
#print axioms Triangles16.Cert.get_code
#print axioms Triangles16.Cert.SharedFrame.cover
#print axioms Triangles16.Cert.viable_of_two
#check Triangles16.Cert.seed_list
#print axioms Triangles16.Cert.seed_list
#print axioms Triangles16.Cert.compact_sound
#print axioms Triangles16.Cert.Listed.advance
#print axioms Triangles16.Cert.ordinary_eight
#print axioms Triangles16.Cert.seeds_cover
#print Triangles16.Cert.audit
#check Triangles16.Cert.both_of_audit
#print axioms Triangles16.Cert.both_of_audit
#print axioms Triangles16.Cert.run_cover
#print axioms Triangles16.Cert.run_step
#print axioms Triangles16.Cert.terminal_run
#print axioms Triangles16.Cert.both_of_blocks
#print axioms Triangles16.Cert.core14_score
#print axioms Triangles16.Cert.core14_checked
#check Triangles16.classify_with_core14
#print axioms Triangles16.classify_with_core14
#print Triangles16.Cert.Safe
#print axioms Triangles16.Cert.safe_of_run
#print axioms Triangles16.Cert.Safe.advance
#check Triangles16.Cert.both_of_safe
#print axioms Triangles16.Cert.both_of_safe
#print axioms Triangles16.Cert.Digits.read_pack
#print axioms Triangles16.Cert.Digits.covered
#print axioms Triangles16.Cert.Grid.hist_eq
#print axioms Triangles16.Cert.Grid.mass_upper
#print axioms Triangles16.Cert.Grid.covers_sound
#print axioms Triangles16.Cert.Trail.step
#print axioms Triangles16.Cert.Trail.start
#print axioms Triangles16.Cert.Eleven.initial
#print axioms Triangles16.Cert.Eleven.sample11_score
#check Triangles16.upper_eleven
#print axioms Triangles16.upper_eleven
#check Triangles16.maximum_eleven
#print axioms Triangles16.maximum_eleven
#check Triangles16.classify_eleven
#print axioms Triangles16.classify_eleven
#print axioms Triangles16.Cert.Grid.step
#print axioms Triangles16.Cert.Grid.fastStep
#print axioms Triangles16.Cert.Grid.dead_safe
#check Triangles16.Cert.Layer14.size
#print axioms Triangles16.Cert.Layer14.verified
#check Triangles16.Cert.Layer13.size
#print axioms Triangles16.Cert.Layer13.verified
#check Triangles16.Cert.Layer12.size
#print axioms Triangles16.Cert.Layer12.size
#print axioms Triangles16.Cert.Layer12.verified
#print axioms Triangles16.Cert.Layer11.Block0_512.verified
#print axioms Triangles16.Cert.Layer11.Block512_512.verified
#print axioms Triangles16.Cert.Layer11.Block1024_512.verified
#print axioms Triangles16.Cert.Layer11.Block1536_512.verified
#print axioms Triangles16.Cert.Layer11.Block2048_512.verified
#print axioms Triangles16.Cert.Layer11.Block2560_512.verified
#print axioms Triangles16.Cert.Layer11.Block3072_512.verified
#print axioms Triangles16.Cert.Layer11.Block3584_512.verified
#print axioms Triangles16.Cert.Layer11.Block4096_512.verified
#print axioms Triangles16.Cert.Layer11.Block4608_512.verified
#print axioms Triangles16.Cert.Layer11.Block5120_512.verified
#print axioms Triangles16.Cert.Layer11.Block5632_512.verified
#print axioms Triangles16.Cert.Layer11.Block6144_512.verified
#print axioms Triangles16.Cert.Layer11.Block6656_512.verified
#print axioms Triangles16.Cert.Layer11.Block7168_512.verified
#print axioms Triangles16.Cert.Layer11.Block7680_512.verified
#print axioms Triangles16.Cert.Layer11.Block8192_512.verified
#print axioms Triangles16.Cert.Layer11.Block8704_512.verified
#print axioms Triangles16.Cert.Layer11.Block9216_512.verified
#print axioms Triangles16.Cert.Layer11.Block9728_512.verified
#print axioms Triangles16.Cert.Layer11.Block10240_512.verified
#print axioms Triangles16.Cert.Layer11.Block10752_512.verified
#print axioms Triangles16.Cert.Layer11.Block11264_512.verified
#print axioms Triangles16.Cert.Layer11.Block11776_512.verified
#print axioms Triangles16.Cert.Layer11.Block12288_512.verified
#print axioms Triangles16.Cert.Layer11.Block12800_512.verified
#print axioms Triangles16.Cert.Layer11.Block13312_512.verified
#print axioms Triangles16.Cert.Layer11.Block13824_512.verified
#print axioms Triangles16.Cert.Layer11.Block14336_512.verified
#print axioms Triangles16.Cert.Layer11.Block14848_512.verified
#print axioms Triangles16.Cert.Layer11.Block15360_512.verified
#print axioms Triangles16.Cert.Layer11.Block15872_512.verified
#print axioms Triangles16.Cert.Layer11.Block16384_512.verified
#print axioms Triangles16.Cert.Layer11.Block16896_512.verified
#print axioms Triangles16.Cert.Layer11.Block17408_512.verified
#print axioms Triangles16.Cert.Layer11.Block17920_512.verified
#print axioms Triangles16.Cert.Layer11.Block18432_110.verified
#check Triangles16.Cert.Layer11.size
#print axioms Triangles16.Cert.Layer11.size
#print axioms Triangles16.Cert.Layer11.verified
#print axioms Triangles16.Cert.Layer10.Block0_512.verified
#print axioms Triangles16.Cert.Layer10.Block512_512.verified
#print axioms Triangles16.Cert.Layer10.Block1024_512.verified
#print axioms Triangles16.Cert.Layer10.Block1536_512.verified
#print axioms Triangles16.Cert.Layer10.Block2048_512.verified
#print axioms Triangles16.Cert.Layer10.Block2560_512.verified
#print axioms Triangles16.Cert.Layer10.Block3072_512.verified
#print axioms Triangles16.Cert.Layer10.Block3584_512.verified
#print axioms Triangles16.Cert.Layer10.Block4096_512.verified
#print axioms Triangles16.Cert.Layer10.Block4608_512.verified
#print axioms Triangles16.Cert.Layer10.Block5120_512.verified
#print axioms Triangles16.Cert.Layer10.Block5632_512.verified
#print axioms Triangles16.Cert.Layer10.Block6144_512.verified
#print axioms Triangles16.Cert.Layer10.Block6656_512.verified
#print axioms Triangles16.Cert.Layer10.Block7168_512.verified
#print axioms Triangles16.Cert.Layer10.Block7680_512.verified
#print axioms Triangles16.Cert.Layer10.Block8192_512.verified
#print axioms Triangles16.Cert.Layer10.Block8704_512.verified
#print axioms Triangles16.Cert.Layer10.Block9216_512.verified
#print axioms Triangles16.Cert.Layer10.Block9728_512.verified
#print axioms Triangles16.Cert.Layer10.Block10240_512.verified
#print axioms Triangles16.Cert.Layer10.Block10752_512.verified
#print axioms Triangles16.Cert.Layer10.Block11264_469.verified
#check Triangles16.Cert.Layer10.size
#print axioms Triangles16.Cert.Layer10.size
#print axioms Triangles16.Cert.Layer10.verified
#print axioms Triangles16.Cert.Layer9.Block0_512.verified
#print axioms Triangles16.Cert.Layer9.Block512_512.verified
#print axioms Triangles16.Cert.Layer9.Block1024_512.verified
#print axioms Triangles16.Cert.Layer9.Block1536_512.verified
#print axioms Triangles16.Cert.Layer9.Block2048_512.verified
#print axioms Triangles16.Cert.Layer9.Block2560_512.verified
#print axioms Triangles16.Cert.Layer9.Block3072_512.verified
#print axioms Triangles16.Cert.Layer9.Block3584_512.verified
#print axioms Triangles16.Cert.Layer9.Block4096_512.verified
#print axioms Triangles16.Cert.Layer9.Block4608_512.verified
#print axioms Triangles16.Cert.Layer9.Block5120_512.verified
#print axioms Triangles16.Cert.Layer9.Block5632_512.verified
#print axioms Triangles16.Cert.Layer9.Block6144_329.verified
#check Triangles16.Cert.Layer9.size
#print axioms Triangles16.Cert.Layer9.size
#print axioms Triangles16.Cert.Layer9.verified
#print axioms Triangles16.Cert.Layer8.Block0_512.verified
#print axioms Triangles16.Cert.Layer8.Block512_512.verified
#print axioms Triangles16.Cert.Layer8.Block1024_512.verified
#print axioms Triangles16.Cert.Layer8.Block1536_512.verified
#print axioms Triangles16.Cert.Layer8.Block2048_512.verified
#print axioms Triangles16.Cert.Layer8.Block2560_174.verified
#check Triangles16.Cert.Layer8.size
#print axioms Triangles16.Cert.Layer8.size
#print axioms Triangles16.Cert.Layer8.verified
#print axioms Triangles16.square_corner_unique
#print axioms Triangles16.outer_minimum
#print axioms Triangles16.Exchange.no_second
#print axioms Triangles16.Exchange.common_min_degree
#check Triangles16.choose_minimum_nine
#print axioms Triangles16.choose_minimum_nine
#print axioms Triangles16.closed_six_double
#print axioms Triangles16.dense_six_of_codegree
#print axioms Triangles16.Generated.score_floor
#check Triangles16.seven_or_double
#print axioms Triangles16.seven_or_double
#print Triangles16.Cert.Trail.DenseRoots
#print axioms Triangles16.Cert.Trail.DenseRoots.eight
#check Triangles16.Cert.Trail.both_of_dense
#print axioms Triangles16.Cert.Trail.both_of_dense
#print Triangles16.Cert.Trail.Roots
#print axioms Triangles16.Cert.Trail.Roots.eight
#print axioms Triangles16.Cert.Trail.covered_of_check
#print axioms Triangles16.Cert.Trail.Extra.size
#check Triangles16.Cert.Trail.Extra.blocked
#print axioms Triangles16.Cert.Trail.Extra.blocked
#check Triangles16.Cert.Trail.both_of_roots
#print axioms Triangles16.Cert.Trail.both_of_roots
#print Triangles16.Cert.Trail.Sources
#print axioms Triangles16.Cert.Trail.fromEight
#print axioms Triangles16.Cert.Trail.Sources.eight
#check Triangles16.Cert.Trail.both_of_sources
#print axioms Triangles16.Cert.Trail.both_of_sources
#print axioms Triangles16.listed15_from_grid12
#check Triangles16.classify_from_grid12
#print axioms Triangles16.classify_from_grid12
#check Triangles16.classify_from_grid14
#print axioms Triangles16.classify_from_grid14
#check Triangles16.classify_from_grid13
#print axioms Triangles16.classify_from_grid13
#check Triangles16.Cert.Trail.normal
#print axioms Triangles16.Cert.Trail.normal
#check Triangles16.Cert.Trail.five
#print axioms Triangles16.Cert.Trail.five
#check Triangles16.Cert.Trail.sixFrames
#print axioms Triangles16.Cert.Trail.sixFrames
#print axioms Triangles16.SimMap.exists_inverse
#print axioms Triangles16.SimMap.of_common_image
#print Triangles16.IsRightIsosceles
#print Triangles16.attainableCounts
#print Triangles16.ExtremalUnique
#print Triangles16.SimMap
example : Triangles16.Conjecture ∧ Triangles16.ExtremalUnique :=
  Triangles16.maximum_sixteen_unique
#check Triangles16.maximum_sixteen_unique
#print axioms Triangles16.maximum_sixteen_unique
#check Triangles16.maximum_sixteen
#print axioms Triangles16.maximum_sixteen
#check Triangles16.upper_sixteen
#print axioms Triangles16.upper_sixteen
#check Triangles16.classify_sixteen
#print axioms Triangles16.classify_sixteen
#check Triangles16.similar_extremizers
#print axioms Triangles16.similar_extremizers
'@
        $report = $commands | lean --stdin
        $report
        Assert-RunSuccess '检查命题与公理'
        Assert-LeanAxiomReport $commands ($report -join [Environment]::NewLine)
        if ($Replay) {
            lean --run src/Replay.lean
            Assert-RunSuccess 'Lean 运行时分层复算'
        }
    }
} finally {
    $env:LEAN_PATH = $beforePath
    $env:LEAN_NUM_THREADS = $beforeThreads
    Pop-Location
}
