"""Check local documentation links and the bilingual 7 x 3 x 3 matrices."""
from functools import lru_cache
from pathlib import Path
import re
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r'\[([^\]\n]+)\]\(([^)\n]+)\)|\[([^\]\n]+)\]\[([\w-]+)\]')


PROFILE_DOCS = {
    'masked-pairs': (('result', 'tree', 'bound', 'parallel', 'matching', 'freeze', 'threshold', 'scope'),
                     ('icde2022.pdf#page=7', 'icde2022.pdf#page=8', '1601.06311#page=9',
                      '2612.03668#page=27'), ('OverlapSelect', 'MaskedTree', 'MaskedPairs')),
    'edit-overlap': (('result', 'overlap', 'charge', 'prefix', 'scope'),
                     ('1601.06311#page=9', '2305.06974#page=9', '2610.28012#page=8',
                      '2612.03668#page=27'),
                     ('OverlapRepair', 'OverlapTree', 'OverlapSelect', 'OverlapCharge',
                      'OverlapPrefix')),
    'fiber-rank': (('result', 'local', 'count', 'sat', 'upper', 'transfer', 'dual', 'scope'),
                   ('2610.11473#page=4', '2610.28012#page=8', '2603.06402#page=4',
                    '2612.03668#page=27', '2611.02650#page=2'),
                   ('FiberRank', 'FiberTags', 'FiberCount')),
    'edit-growth': (('result', 'packing', 'upper', 'groups', 'transfer', 'scope'),
                    ('1406.2440#page=1', '1601.06311#page=10', '2610.28012#page=7',
                     '2611.02650#page=2', '2612.03668#page=27'),
                    ('EditPacking', 'EditGroups')),
    'window-fold': (('result', 'layout', 'clock', 'core', 'truss', 'cost', 'upper', 'scope'),
                    ('2309.11843#page=4', 'p726-tan.pdf#page=6', '2611.06387#page=14',
                     '2606.11582#page=3', 'TCS249.pdf#page=3', '1511.06773#page=14'),
                    ('WindowFold', 'WindowBands', 'WindowVolume', 'WindowTicks')),
    'interval-peel': (('result', 'proof', 'events', 'scope'),
                      ('cs/0202039#page=2', 'segment_tree.html', '2309.11843#page=10',
                       'p726-tan.pdf#page=6', '2606.11582#page=3'),
                      ('IntervalPeel',)),
    'bitruss-peak': (('result', 'clock', 'upper', 'host', 'lower', 'scope'),
                     ('15/22/5300', '1707.08272#page=3', 'LIPIcs.SAND.2022.18.pdf#page=14',
                      '2504.10748#page=4', '1511.06773#page=14', '2610.29776'),
                     ('PeakBox', 'PeakProbe', 'PeakFreeze', 'PeakQuota', 'PeakClock')),
    'cube-depth': (('result', 'terminal', 'block', 'game', 'formula', 'rank', 'rounds', 'hosts', 'recognition', 'scope'),
                   ('STACS.2025.66.pdf#page=9', 'questions/52546/', '2301.00136#page=1',
                    'monotonednf.pdf#page=1', '10.1137/0217078', 'Q32.pdf#page=3'),
                   ('CubeSix', 'CubeTerminal', 'CubeBlock', 'CubeFocus', 'CubeChoice', 'CubeGame',
                    'CubeFormula', 'CubeRank')),
    'chain-depth': (('result', 'gate', 'end', 'game', 'cost', 'host', 'scope'),
                    ('STACS.2025.66.pdf#page=7', 'questions/52546/', '2301.00136#page=1',
                     '2505.07604#page=1', '2603.28031#page=1', 'TBD2024.pdf#page=5'),
                    ('ChainDepth', 'ChainGuard', 'ChainChoice', 'ChainModel', 'ChainGame')),
    'core-forest': (('result', 'cuts', 'image', 'converse', 'probes', 'clock', 'lift', 'scope'),
                    ('TBD2024.pdf#page=5', '2505.07604#page=1', 'LIPIcs.CCC.2017.27.pdf#page=7',
                     '2410.02665#page=9', 'STACS.2025.66.pdf', '2509.13584#page=15'),
                    ('CoreForest', 'ForestLoss', 'ForestProbes', 'ForestClock', 'ForestLift')),
    'menu-shift': (('result', 'cost', 'code', 'guard', 'degree', 'contact', 'four', 'weight', 'scope'),
                   ('S0895480101384633', '10.1016/j.tcs.2008.08.034', 'p2185-qin.pdf#page=2',
                    '2309.11843#page=3', 'p1546-liao.pdf#page=3', 'icdt_asy.pdf#page=2'),
                   ('MenuShift', 'MenuCode', 'MenuGuard', 'MenuContact', 'MenuWeight')),
    'batch-game': (('result', 'upper', 'slots', 'rails', 'support', 'degree', 'parts',
                    'scalar', 'scope'),
                   ('10.1016/j.tcs.2008.08.034', '1104.5098#page=7', 'STACS.2025.66.pdf',
                    '2301.00136#page=4', 'Graph_Pattern_Queries_Using_Views.pdf'),
                   ('BatchSlots', 'BatchTiming', 'BatchGame', 'BatchRails', 'BatchVisible')),
    'exact-probes': (('result', 'pair', 'rounds', 'depth', 'scalar', 'degree', 'support',
                      'parts', 'scope'),
                     ('2009INS_MDQ.pdf', '2301.00136#page=4', '1104.5098#page=7',
                      'STACS.2025.66.pdf', 'TBD2024.pdf#page=5'),
                     ('ExactMarker', 'ExactTree', 'ExactScalar', 'ExactRails', 'ExactRounds')),
    'probe-cover': (('result', 'cover', 'packets', 'family', 'pairs', 'time', 'support',
                     'fringe', 'index', 'cone', 'alarm', 'scope'),
                    ('TBD2024.pdf#page=5', 'certif.pdf', 'BU07.pdf', 'cohen.pdf', 'SIGMOD14.pdf'),
                    ('ProbePalette', 'ProbeCover', 'ProbeCost', 'ProbeIndex')),
    'three-profiles': (('result', 'code', 'choices', 'core', 'support', 'cost', 'scope'),
                       ('CIKM17_MLCores.pdf', 'p505-behrouz.pdf', 'sharpclique.pdf'),
                       ('QuotaBirth', 'QuotaOrder')),
    'arc-budget': (('result', 'tests', 'merge', 'degree', 'support', 'cost'),
                   ('p1546-liao.pdf', 'p2199-tian.pdf', 'p2654-luo.pdf', 'ICDE65448.2025.00058'),
                   ('ArcMerge', 'ArcChunk', 'ArcOffset')),
}
TRACE_SECTIONS = ('result', 'merge', 'cells', 'codes', 'layout', 'degree', 'simplex', 'cost', 'scope')
SOLO_SECTIONS = ('result', 'signed', 'time', 'selector', 'wing', 'quota', 'patterns', 'scope')
HIGH_SECTIONS = ('result', 'lift', 'two', 'align', 'merge', 'family', 'time', 'scope')
STAR_PAIR_SECTIONS = ('result', 'barrier', 'rings', 'truss', 'selector', 'patterns', 'online', 'scope')
CAUSE_SECTIONS = ('result', 'models', 'selector', 'shared', 'peeling', 'oracle', 'online', 'scope')
FAN_SECTIONS = ('result', 'geometry', 'rule', 'strip', 'trace', 'gate', 'cost')
SIX_SECTIONS = ('result', 'site', 'freeze', 'cost', 'scope')
FIVE_SECTIONS = ('result', 'rule', 'transfer', 'trace', 'blocks', 'freeze', 'cost', 'scope')
QUIET_SECTIONS = ('result', 'site', 'contact', 'freeze', 'compiler', 'cost', 'scope')
RANK_SECTIONS = ('result', 'five', 'switch', 'off', 'freeze', 'cost', 'scope')
BLEND_SECTIONS = ('result', 'unit', 'ports', 'geometry', 'compiler', 'backup', 'freeze', 'cost', 'scope')
BATCH_SECTIONS = ('result', 'boxes', 'decode', 'schedule', 'product', 'triple', 'higher', 'scope')
WINDOW_SECTIONS = ('result', 'trace', 'count', 'parity', 'single', 'cone', 'parallel', 'scope')
COUPLE_SECTIONS = ('result', 'graph', 'repair', 'degree', 'filter', 'host', 'ice', 'load', 'random', 'scope')
READOUT_SECTIONS = ('result', 'rank', 'score', 'cells', 'switch', 'pair', 'ice', 'scope')
FORK_SECTIONS = ('result', 'capacity', 'seed', 'search', 'bridge', 'freeze', 'lift', 'cost', 'scope')


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


@lru_cache(None)
def anchors(path):
    s = path.read_text(encoding='utf-8')
    manual = re.findall(r'<a (?:id|name)="([^"]+)"', s)
    require(len(manual) == len(set(manual)), f'Duplicate anchor in {path}')
    names = set(manual)
    for title in re.findall(r'^#{1,6} (.*)$', s, re.M):
        names.add(re.sub(r'[^\w -]', '', title.lower()).replace(' ', '-'))
    return names


def links(path, line, refs):
    result = []
    for _, dest, _, key in LINK.findall(line):
        if key:
            require(key in refs, f'{path} missing [{key}]')
            dest = refs[key]
        result.append(dest)
        if dest.startswith(('https://', 'http://')):
            continue
        name, _, anchor = unquote(dest).partition('#')
        target = (path.parent/name).resolve() if name else path
        require(target.exists(), f'{path} missing {dest}')
        if anchor and target.suffix == '.md':
            require(anchor in anchors(target), f'{path} missing anchor {dest}')
    return tuple(result)


def candidate_lines(body):
    for line in body.splitlines():
        if re.match(r'\*\*\[[^\]]*(?:[Cc]andidate\b|候选)', line):
            yield line


def check(path):
    body = path.read_text(encoding='utf-8')
    refs = dict(re.findall(r'^\[([\w-]+)\]: (\S+)$', body, re.M))
    all_links = links(path, body, refs)
    matrix = []
    if path.parent == ROOT and path.name in ('README.md', 'README.zh.md'):
        review = (ROOT/'docs/PRIORITY.md').read_text()
        # Evidence navigation only. A URL cannot establish scholarly priority.
        for line in candidate_lines(body):
            match = re.search(r'docs/PRIORITY.md#([a-z-]+)', line)
            require(match, f'{path} candidate without a literature comparison: {line}')
            section = review.split(f'<a name="{match[1]}"></a>', 1)[1].split('<a name=', 1)[0]
            require('](https://' in section, f'{path} no sources for {match[1]}')
            require(any(label in section for label in
                        ('**Search limits.', '**Search scope.', '**Scope.')),
                    f'{path} missing review scope for {match[1]}')
            if match[1] in PROFILE_DOCS:
                tag = match[1]
                sections, papers, _ = PROFILE_DOCS[tag]
                doc = tag.upper()+'.md'
                require({f'{doc}#{k}' for k in sections} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', *papers)),
                        f'{path} missing {tag} comparisons')
            if match[1] == 'trace-budget':
                require({f'TRACE-BUDGET.md#{k}' for k in TRACE_SECTIONS} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '2301.04235',
                                's00454-003-2859-z.pdf#page=2', 'Oct3-2023.pdf#page=422')),
                        f'{path} missing incidence pattern comparisons')
            if match[1] == 'single-input':
                require({f'SINGLE-INPUT.md#{k}' for k in SOLO_SECTIONS} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '3786618',
                                'SIGMOD2026-BiCore.pdf#page=7', '2203.13712',
                                '2309.11843#page=3', 'AlgMet.pdf#page=49')),
                        f'{path} missing one-record comparisons')
            if match[1] == 'high-core':
                require({f'HIGH-CORE.md#{k}' for k in HIGH_SECTIONS} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits',
                                '1207.4567#page=3', 'GolombRuler.html', '2309.11843#page=3')),
                        f'{path} missing input budget comparisons')
            if match[1] == 'star-pair':
                require({f'STAR-PAIR.md#{k}' for k in STAR_PAIR_SECTIONS} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits',
                                '2509.13584#page=35', '2502.05348#page=7')),
                        f'{path} missing two-table comparisons')
            if match[1] == 'causes':
                require({f'CAUSES.md#{k}' for k in CAUSE_SECTIONS} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits',
                                'goldsmith_2008.pdf#page=5', 'icde22-msbc-tr.pdf#page=3')),
                        f'{path} missing simultaneous representation comparisons')
            if match[1] == 'fan':
                require({'https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2',
                         'https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4',
                         'https://arxiv.org/pdf/2509.13584#page=37',
                         'https://arxiv.org/pdf/1601.06311#page=9',
                         *(f'FAN.md#{k}' for k in FAN_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '全局')),
                        f'{path} missing maximal loss comparisons')
            if match[1] == 'six':
                require({'https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2',
                         'https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4',
                         'https://arxiv.org/pdf/2509.13584#page=37',
                         *(f'SIX.md#{k}' for k in SIX_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '全局')),
                        f'{path} missing rank six comparisons')
            if match[1] == 'five':
                require({'https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2',
                         'https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4',
                         'https://arxiv.org/pdf/2509.13584#page=37',
                         *(f'FIVE.md#{k}' for k in FIVE_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '全局')),
                        f'{path} missing rank five comparisons')
            if match[1] == 'quiet':
                require({'https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2',
                         'https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4',
                         'https://arxiv.org/pdf/2509.13584#page=37',
                         *(f'QUIET.md#{k}' for k in QUIET_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '全局')),
                        f'{path} missing global comparisons')
            if match[1] == 'rank-switch':
                require({'https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2',
                         'https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4',
                         'https://arxiv.org/pdf/2509.13584#page=37',
                         *(f'RANK-SWITCH.md#{k}' for k in RANK_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '全局')),
                        f'{path} missing rank comparisons')
            if match[1] == 'blend':
                require({'https://www.vldb.org/pvldb/vol18/p2185-qin.pdf#page=2',
                         'https://qiangshenghua.github.io/papers/cocoon24full.pdf#page=4',
                         'https://arxiv.org/pdf/2509.13584#page=15',
                         *(f'BLEND.md#{k}' for k in BLEND_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '双支撑')),
                        f'{path} missing joint support comparisons')
            if match[1] == 'tensor-batch':
                require({'https://arxiv.org/pdf/2611.06813#page=5',
                         'https://arxiv.org/pdf/2610.10494#page=2',
                         'https://arxiv.org/pdf/2611.37796#page=38',
                         *(f'TENSOR-BATCH.md#{k}' for k in BATCH_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '预印本')),
                        f'{path} missing tensor and dynamic comparisons')
            if match[1] == 'windows':
                require({'https://www.wisdom.weizmann.ac.il/~naor/PAPERS/splitters.pdf#page=2',
                         'https://arxiv.org/pdf/1001.0405#page=1',
                         'https://who.paris.inria.fr/Anne.Canteaut/MPRI/rm.pdf#page=9',
                         'https://people.csail.mit.edu/rrw/cs294-2018/ac0-switching-lemma.pdf#page=2',
                         *(f'WINDOWS.md#{k}' for k in WINDOW_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '通用集合')),
                        f'{path} missing universal sets or parity comparison')
            if match[1] == 'couples':
                require({'https://www.renyi.hu/~tardos/erdospyber.pdf#page=4',
                         'https://arxiv.org/pdf/2611.39095#page=4',
                         'https://web.eecs.umich.edu/~pettie/papers/DynamicSetIntersection.pdf#page=1',
                         *(f'COUPLES.md#{k}' for k in COUPLE_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '匹配条件')),
                        f'{path} missing activation or biclique comparison')
            if match[1] == 'sections':
                require({'https://ftp.gwdg.de/pub/EMIS/journals/EJC/Surveys/ds17.pdf#page=15',
                         'https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=1',
                         'https://math.haifa.ac.il/raphy/papers/global-sum-dist.pdf#page=1',
                         *(f'SECTIONS.md#{k}' for k in READOUT_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '共形性')),
                        f'{path} missing section or polynomial-method comparison')
            if match[1] == 'fork':
                require({'https://arxiv.org/pdf/1812.08128#page=2',
                         'https://fanchung.ucsd.edu/mypaps/fanpap/106maxedges.pdf#page=1',
                         'https://arxiv.org/pdf/1601.06311#page=7',
                         'https://arxiv.org/pdf/1511.06773#page=14',
                         *(f'FORK.md#{k}' for k in FORK_SECTIONS)} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and all(s in section for s in ('候选贡献', 'Search limits', '2K_2')),
                        f'{path} missing history comparison or prior special cases')
            if match[1] == 'ridge-stream':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'RIDGE-STREAM.md#{key}' for key in
                         ('result', 'read', 'join', 'host', 'freeze', 'lower', 'models', 'scope')}
                        <= set(links(ROOT/'docs/PRIORITY.md', section, {}))
                        and 'https://arxiv.org/pdf/2312.09331#page=18' in section,
                        f'{path} missing comparison for online prefix accounting')
            if match[1] == 'sparse-stream':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'SPARSE-STREAM.md#{key}' for key in
                         ('result', 'history', 'index', 'stars', 'trade', 'hosts', 'lower', 'scope')}
                        <= set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing comparison for bounded edit histories')
            if match[1] == 'contact-filters':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'CONTACT-FILTERS.md#{key}' for key in
                         ('result', 'limit', 'count', 'rows', 'sparse', 'hard')}
                        <= set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing comparison for intersection shapes')
            if match[1] == 'facet-rows':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'FACET-ROWS.md#{key}' for key in
                         ('result', 'upper', 'freeze', 'models', 'rectangle', 'cost')}
                        <= set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing comparison for individual participation')
            if match[1] == 'tree-probes':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'TREE-PROBES.md#{key}' for key in
                         ('result', 'upper', 'lower', 'graph', 'rows')}
                        <= set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing comparison for fixed-address tree reads')
            if match[1] == 'mixed-ports':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'MIXED-PORTS.md#{key}' for key in
                         ('result', 'cover', 'switch', 'parallel', 'online', 'pair', 'scope')}
                        <= set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing comparison for mixed ports')
            if match[1] == 'type-kernel':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'TYPE-KERNEL.md#{key}' for key in ('result', 'half', 'lower', 'wires', 'clique')}
                        <= set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing comparison for connected type graphs')
            if match[1] == 'star-quotas':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'STAR-QUOTAS.md#{key}' for key in ('result', 'half', 'lower', 'parallel', 'clique')}
                        <= set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing prior work on star quotas')
            if match[1] == 'port-states':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'PORT-STATES.md#{key}' for key in ('upper', 'gates', 'clique', 'online')} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing prior work on port states')
            if match[1] == 'mutual':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'MUTUAL.md#{key}' for key in ('gates', 'gap', 'online')} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing review of mutual support')
            if match[1] == 'quota-flow':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'QUOTA-FLOW.md#{key}' for key in ('circuit', 'forest', 'ports')} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing review of type quota results')
            if match[1] == 'peer-layers':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'PEER-LAYERS.md#{key}' for key in ('graph', 'bound', 'matrix', 'parallel')} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing review of parallel and online claims')
            if match[1] == 'total-quota':
                require('候选贡献' in section and 'Search limits' in section and
                        {f'TOTAL-QUOTA.md#{key}' for key in ('cap', 'point', 'event')} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing prior work comparison for total quotas')
            if match[1] == 'cover-family':
                require('候选贡献' in section and 'Search limits' in section and
                        {'COVER-FAMILY.md#matching', 'COVER-FAMILY.md#probe'} <=
                        set(links(ROOT/'docs/PRIORITY.md', section, {})),
                        f'{path} missing scope of matching and single-probe claims')
            if match[1] == 'role-product':
                require('候选贡献' in section and 'Search limits' in section and
                        'ROLE-PRODUCT.md#xor' in section, f'{path} missing XOR review scope')
        contributions = body.split('<a name="contributions"></a>', 1)
        require(len(contributions) == 2, f'{path} missing contributions')
        spotlight = contributions[1].split('<a name="core"></a>', 1)[0]
        require(r'B_{\min}=\max(1,r-p+2)' in spotlight, f'{path} missing birth threshold')
        require(r'U=d+2+\max(0,d+2-p),\qquad V=D+2,\qquad T=\min(U,V)' in spotlight,
                f'{path} missing uniform-rank thresholds')
        require(r'T=\min(D+2,2d+2)' in spotlight, f'{path} missing typed threshold')
        lines = spotlight.splitlines()
        for i, row in enumerate(lines):
            if not row.startswith('|') or re.fullmatch(r'\|[-:| ]+\|', row):
                continue
            if i+1 < len(lines) and lines[i+1].startswith('|---'):
                continue
            targets = links(path, row, refs)
            require(targets, f'{path} missing contribution evidence in {row}')
            matrix.append(targets)
        evidence = {url for row in matrix for url in row}
        require({f'docs/CONTACT-FILTERS.md#{label}' for label in
                 ('result', 'limit', 'build', 'count', 'rows', 'sparse', 'hard', 'scope')}
                <= set(all_links) and {'#contact-filters', 'THEOREMS.md#contact-filters',
                    'docs/PRIORITY.md#contact-filters', 'scripts/contact_filters.py',
                    'scripts/check_contact_filters.py'} <= set(all_links)
                and {f'Lean/Incidence/Contact{mod}.lean' for mod in
                     ('Test', 'Geometry', 'Scale', 'Budget', 'Peel', 'Lift', 'Packing')}
                <= set(all_links), f'{path} missing intersection proofs')
        uniform = [r.split('|') for r in body.splitlines()
                   if r.startswith(('| Uniform hypergraph |', '| 均匀超图 |'))]
        require(len(uniform) == 3 and all('docs/CONTACT-FILTERS.md#' in r[3]
                and 'docs/PRIORITY.md#contact-filters' in r[5] for r in uniform)
                and all('docs/CONTACT-FILTERS.md#hard' in uniform[1][i] for i in (2, 3, 4)),
                f'{path} incomplete uniform hypergraph navigation')
        require({f'docs/FACET-ROWS.md#{label}' for label in
                 ('result', 'upper', 'freeze', 'models', 'rectangle', 'cost', 'scope')}
                <= set(all_links) and {'#facet-rows', 'THEOREMS.md#facet-rows',
                    'docs/PRIORITY.md#facet-rows', 'scripts/facet_rows.py',
                    'scripts/check_facet_rows.py'} <= set(all_links)
                and {f'Lean/Incidence/Facet{mod}.lean' for mod in
                     ('Debt', 'Gate', 'Blocks', 'Freeze', 'Peer')} <= set(all_links),
                f'{path} missing evidence for the local counts')
        clique = body.split('<a name="clique"></a>', 1)[1]
        cells = [r.split('|') for r in clique.splitlines()
                 if r.startswith('| ') and r.count('|') == 6][1:8]
        require(len(cells) == 7 and all('docs/FACET-ROWS.md#' in r[3]
                and 'docs/PRIORITY.md#facet-rows' in r[5] for r in cells),
                f'{path} missing model or priority link in the Clique matrix')
        summary = body.split('<a name="six"></a>', 1)[1].split('<a name="fan"></a>', 1)[0]
        budgets = [line for line in summary.splitlines() if line.startswith('| [5](')]
        require(len(budgets) == 2 and all(k in budgets[0] for k in
                (r'C=1', r'K\le4', r'D\le2', r'D\le3', 'docs/FAN.md#rule')) and
                all(k in budgets[1] for k in (r'C\ge2', r'K\ge5', 'D=0', 'docs/FAN.md#result')),
                f'{path} missing rank-five completion and loss budgets')
        for tag, (sections, _, modules) in PROFILE_DOCS.items():
            stem = tag.replace('-', '_')
            needed = {f'docs/{tag.upper()}.md#{k}' for k in sections}
            needed.update(f'Lean/Incidence/{m}.lean' for m in modules)
            needed.update((f'#{tag}', f'THEOREMS.md#{tag}', f'docs/PRIORITY.md#{tag}',
                           f'scripts/check_{stem}.py'))
            if tag == 'masked-pairs':
                needed.add('scripts/masked_pairs.py')
                require('docs/MASKED-PAIRS.md#matching' in cells[-1][3]
                        and 'docs/MASKED-PAIRS.md#parallel' in cells[-1][4]
                        and 'docs/PRIORITY.md#masked-pairs' in cells[-1][5],
                        f'{path} missing graph plus triple layer evidence')
            if tag == 'edit-overlap':
                needed.add('scripts/edit_overlap.py')
                require('docs/EDIT-OVERLAP.md#result' in cells[-1][3]
                        and 'docs/PRIORITY.md#edit-overlap' in cells[-1][5],
                        f'{path} missing mixed-batch bound in the hyperclique row')
            if tag == 'fiber-rank':
                needed.update(('paper/fiber-rank.pdf', 'paper/fiber-rank.tex', 'scripts/fiber_rank.py'))
                require('docs/FIBER-RANK.md#result' in cells[-1][2]
                        and 'docs/FIBER-RANK.md#transfer' in cells[-1][3]
                        and 'docs/FIBER-RANK.md#dual' in cells[-1][4]
                        and 'docs/PRIORITY.md#fiber-rank' in cells[-1][5],
                        f'{path} missing rank exponent evidence in the hyperclique row')
            if tag == 'edit-growth':
                needed.add('scripts/rank_cap.py')
                require('docs/EDIT-GROWTH.md#transfer' in cells[-1][3]
                        and 'docs/EDIT-GROWTH.md#upper' in cells[-1][4]
                        and 'docs/PRIORITY.md#edit-growth' in cells[-1][5],
                        f'{path} missing edit-degree links in the hyperclique row')
            if tag in ('window-fold', 'interval-peel'):
                needed.add(f'scripts/{stem}.py')
            if tag == 'cube-depth':
                needed.add('scripts/check_cube_rank.py')
                for family in ('core', 'truss', 'clique'):
                    part = body.split(f'<a name="{family}"></a>', 1)[1].split('<a name=', 1)[0]
                    rows = [r for r in part.splitlines() if r.startswith('| ') and r.count('|') == 6][1:8]
                    require(len(rows) == 7 and all('docs/CUBE-DEPTH.md#hosts' in r for r in rows),
                            f'{path} missing coordinate-probe transfer in {family}')
            if tag == 'chain-depth':
                needed.add('scripts/check_chain_hosts.py')
            if tag == 'core-forest':
                needed.update(('scripts/check_forest_clock.py', 'scripts/check_forest_lift.py'))
            if tag == 'menu-shift':
                needed.add('scripts/check_menu_hosts.py')
            if tag == 'batch-game':
                needed.add('scripts/check_batch_parts.py')
            if tag == 'probe-cover':
                needed.update(('scripts/probe_program.py', 'scripts/check_probe_channels.py'))
            if tag == 'three-profiles':
                needed.add('scripts/three_profiles.py')
            require(needed <= set(all_links), f'{path} missing {tag} evidence')
        require({f'docs/TRACE-BUDGET.md#{k}' for k in TRACE_SECTIONS} <= set(all_links)
                and {'#trace-budget', 'THEOREMS.md#trace-budget', 'docs/PRIORITY.md#trace-budget',
                     'scripts/trace_budget.py', 'scripts/check_trace_budget.py'} <= set(all_links)
                and {f'Lean/Incidence/Trace{mod}.lean' for mod in
                     ('Union', 'Cell', 'Count', 'Test', 'Gate')} <= set(all_links),
                f'{path} missing input pattern proofs')
        panel = body.split('<a name="trace-budget"></a>', 1)[1].split('<a name="single-input"></a>', 1)[0]
        require(all(s in panel for s in ('2q+1', '(2b+4)^3', '2m-b', '2m-3', '2m-4')),
                f'{path} missing input pattern size conditions')
        require({f'docs/SINGLE-INPUT.md#{k}' for k in SOLO_SECTIONS} <= set(all_links)
                and {'#single-input', 'THEOREMS.md#single-input', 'docs/PRIORITY.md#single-input',
                     'scripts/single_input.py', 'scripts/check_single_input.py',
                     'scripts/one_cell.py', 'scripts/check_one_cell.py'} <= set(all_links)
                and {f'Lean/Incidence/Solo{mod}.lean' for mod in
                     ('Quota', 'Window', 'Board')} <= set(all_links),
                f'{path} missing single-record evidence')
        require({f'docs/HIGH-CORE.md#{k}' for k in HIGH_SECTIONS} <= set(all_links)
                and {'#high-core', 'THEOREMS.md#high-core', 'docs/PRIORITY.md#high-core',
                     'scripts/high_core.py', 'scripts/check_high_core.py'} <= set(all_links)
                and {f'Lean/Incidence/Star{mod}.lean' for mod in
                     ('Level', 'Splice', 'Fork', 'Observed', 'Share')} <= set(all_links),
                f'{path} missing input budget links')
        require({f'docs/STAR-PAIR.md#{k}' for k in STAR_PAIR_SECTIONS} <= set(all_links)
                and {'#star-pair', 'THEOREMS.md#star-pair', 'docs/PRIORITY.md#star-pair',
                     'scripts/star_pair.py', 'scripts/check_star_pair.py'} <= set(all_links)
                and {f'Lean/Incidence/Star{mod}.lean' for mod in
                     ('Barrier', 'Feedback', 'Switch', 'Pattern')} <= set(all_links),
                f'{path} missing full-table links')
        require({f'docs/CAUSES.md#{k}' for k in CAUSE_SECTIONS} <= set(all_links)
                and {'#causes', 'THEOREMS.md#causes', 'docs/PRIORITY.md#causes',
                     'scripts/causes.py', 'scripts/check_causes.py',
                     'scripts/check_cause_models.py'} <= set(all_links)
                and {f'Lean/Incidence/Cause{mod}.lean' for mod in
                     ('Table', 'Keyed', 'Oracle', 'Hub', 'Clique')} <= set(all_links),
                f'{path} missing simultaneous representation links')
        require({f'docs/FAN.md#{k}' for k in FAN_SECTIONS} <= set(all_links)
                and {'#fan', 'THEOREMS.md#fan', 'docs/PRIORITY.md#fan',
                     'scripts/fan.py', 'scripts/check_fan.py'} <= set(all_links)
                and {f'Lean/Incidence/Fan{mod}.lean' for mod in
                     ('Strip', 'Prune', 'Read', 'Loss', 'Gate')} <= set(all_links)
                and all('docs/PRIORITY.md#fan' in r[5] and 'docs/FAN.md#' in r[3]
                        for r in uniform)
                and all('docs/FAN.md#' in uniform[1][i] for i in (2, 4)),
                f'{path} missing maximal loss readouts')
        require({f'docs/SIX.md#{k}' for k in SIX_SECTIONS} <= set(all_links)
                and {'#six', 'THEOREMS.md#six', 'docs/PRIORITY.md#six',
                     'scripts/quiet.py', 'scripts/check_six.py'} <= set(all_links)
                and {f'Lean/Incidence/Six{mod}.lean' for mod in
                     ('Blocks', 'Ranks')} <= set(all_links)
                and all('docs/PRIORITY.md#six' in r[5] and 'docs/SIX.md#' in r[3]
                        for r in uniform)
                and all('docs/SIX.md#' in uniform[1][i] for i in (2, 4)),
                f'{path} missing rank six readouts')
        require({f'docs/FIVE.md#{k}' for k in FIVE_SECTIONS} <= set(all_links)
                and {'#five', 'THEOREMS.md#five', 'docs/PRIORITY.md#five',
                     'scripts/five.py', 'scripts/five_certificate.py', 'scripts/check_five.py'} <= set(all_links)
                and {f'Lean/Incidence/Five{mod}.lean' for mod in
                     ('Read', 'Prune', 'Trace', 'Cap', 'Blocks')} <= set(all_links)
                and all('docs/PRIORITY.md#five' in r[5] and 'docs/FIVE.md#' in r[3]
                        for r in uniform)
                and all('docs/FIVE.md#' in uniform[1][i] for i in (2, 4)),
                f'{path} missing rank five readouts')
        require({f'docs/QUIET.md#{k}' for k in QUIET_SECTIONS} <= set(all_links)
                and {'#quiet', 'THEOREMS.md#quiet', 'docs/PRIORITY.md#quiet',
                     'scripts/quiet.py', 'scripts/check_quiet.py'} <= set(all_links)
                and {f'Lean/Incidence/Quiet{mod}.lean' for mod in
                     ('Join', 'Cut', 'Flow', 'Hit', 'Freeze')} <= set(all_links)
                and all('docs/PRIORITY.md#quiet' in r[5] and 'docs/QUIET.md#' in r[3]
                        for r in uniform)
                and all('docs/QUIET.md#' in uniform[1][i] for i in (2, 4)),
                f'{path} missing global promotion or frozen layers')
        require({f'docs/RANK-SWITCH.md#{k}' for k in RANK_SECTIONS} <= set(all_links)
                and {'#rank-switch', 'THEOREMS.md#rank-switch', 'docs/PRIORITY.md#rank-switch',
                     'scripts/rank_switch.py', 'scripts/check_rank_switch.py'} <= set(all_links)
                and {f'Lean/Incidence/Relay{mod}.lean' for mod in
                     ('Join', 'Budget', 'Switch', 'Freeze')} <= set(all_links)
                and all('docs/PRIORITY.md#rank-switch' in r[5] and 'docs/RANK-SWITCH.md#' in r[3]
                        for r in uniform)
                and all('docs/RANK-SWITCH.md#' in uniform[1][i] for i in (2, 4)),
                f'{path} missing rank boundary or frozen target')
        require({f'docs/BLEND.md#{k}' for k in BLEND_SECTIONS} <= set(all_links)
                and {'#blend', 'THEOREMS.md#blend', 'docs/PRIORITY.md#blend',
                     'scripts/blend.py', 'scripts/check_blend.py'} <= set(all_links)
                and {f'Lean/Incidence/Blend{mod}.lean' for mod in
                     ('Unit', 'Cover', 'Pairs', 'Flow', 'Feedback', 'Scale', 'Freeze')} <= set(all_links)
                and all('docs/PRIORITY.md#blend' in r[5] and 'docs/BLEND.md#' in r[3] for r in uniform)
                and 'docs/BLEND.md#unit' in uniform[1][3]
                and all('docs/BLEND.md#' in uniform[1][i] for i in (2, 4)),
                f'{path} missing joint support proof or restrictions')
        require({f'docs/TENSOR-BATCH.md#{k}' for k in BATCH_SECTIONS} <= set(all_links)
                and {'#tensor-batch', 'THEOREMS.md#tensor-batch', 'docs/PRIORITY.md#tensor-batch',
                     'scripts/tensor_batch.py', 'scripts/check_tensor_batch.py'} <= set(all_links)
                and {f'Lean/Incidence/Batch{mod}.lean' for mod in
                     ('Box', 'Weight', 'Triangle', 'Product', 'Cost')} <= set(all_links)
                and 'docs/TENSOR-BATCH.md#result' in cells[6][3]
                and 'docs/PRIORITY.md#tensor-batch' in cells[6][5],
                f'{path} missing batch proof or hypergraph cell')
        require({f'docs/WINDOWS.md#{label}' for label in WINDOW_SECTIONS} <= set(all_links)
                and {'#windows', 'THEOREMS.md#windows', 'docs/PRIORITY.md#windows',
                     'scripts/window_index.py', 'scripts/check_windows.py'} <= set(all_links)
                and {f'Lean/Incidence/Window{mod}.lean' for mod in
                     ('Trace', 'Decode', 'Parity', 'Cone', 'Bits')}
                <= set(all_links), f'{path} missing induced-subgraph proof')
        require(all('docs/WINDOWS.md#scope' in r[3] and 'docs/PRIORITY.md#windows' in r[5]
                    for r in cells) and 'docs/WINDOWS.md#single' in cells[6][3]
                and 'docs/WINDOWS.md#parallel' in cells[6][4],
                f'{path} missing count or parity transfer in the matrix')
        require({f'docs/COUPLES.md#{label}' for label in COUPLE_SECTIONS} <= set(all_links)
                and {'#couples', 'THEOREMS.md#couples', 'docs/PRIORITY.md#couples',
                     'scripts/couple_host.py', 'scripts/couple_index.py',
                     'scripts/check_couples.py'} <= set(all_links)
                and {f'Lean/Incidence/Couple{mod}.lean' for mod in
                     ('Graph', 'Decode', 'Repair', 'Trace', 'Host', 'Ice', 'Load', 'Batch')}
                <= set(all_links), f'{path} missing activation proof')
        require(all('docs/COUPLES.md#scope' in r[3] for r in cells)
                and 'docs/COUPLES.md#filter' in cells[6][3]
                and 'docs/PRIORITY.md#couples' in cells[6][5],
                f'{path} missing activation in the matrix')
        require({f'docs/SECTIONS.md#{label}' for label in READOUT_SECTIONS} <= set(all_links)
                and {'#sections', 'THEOREMS.md#sections', 'docs/PRIORITY.md#sections',
                     'scripts/section_host.py', 'scripts/section_index.py',
                     'scripts/check_sections.py'} <= set(all_links)
                and {f'Lean/Incidence/Section{mod}.lean' for mod in
                     ('Read', 'Rank', 'Cell', 'Code', 'Boundary', 'Switch', 'Ice')}
                <= set(all_links), f'{path} missing support-to-birth proof')
        require(all('docs/SECTIONS.md#scope' in r[4] for r in cells)
                and 'docs/SECTIONS.md#switch' in cells[6][3]
                and 'docs/PRIORITY.md#sections' in cells[6][5],
                f'{path} missing support and birth conversion in the matrix')
        require({f'docs/FORK.md#{label}' for label in FORK_SECTIONS} <= set(all_links)
                and {'#fork', 'THEOREMS.md#fork', 'docs/PRIORITY.md#fork',
                     'scripts/fork_host.py', 'scripts/fork_index.py',
                     'scripts/check_fork.py'} <= set(all_links)
                and {f'Lean/Incidence/Fork{mod}.lean' for mod in
                     ('Cover', 'Bound', 'Seed', 'Mask', 'Bridge', 'Layer', 'Cone')}
                <= set(all_links), f'{path} missing proof of bounded birth recovery')
        require(all('docs/FORK.md#scope' in r[3]
                    and 'docs/PRIORITY.md#fork' in r[5] for r in cells),
                f'{path} missing transfer or prior work for the third birth')
        require({f'docs/RIDGE-STREAM.md#{label}' for label in
                 ('result', 'read', 'join', 'host', 'freeze', 'lower', 'models', 'scope')}
                <= set(all_links) and {'#ridge-stream', 'THEOREMS.md#ridge-stream',
                    'docs/PRIORITY.md#ridge-stream', 'scripts/ridge_index.py',
                    'scripts/check_ridge_index.py'} <= set(all_links)
                and {f'Lean/Incidence/Ridge{mod}.lean' for mod in
                     ('Read', 'Join', 'Level', 'Matrix', 'Cost', 'Window')}
                <= set(all_links), f'{path} missing online prefix evidence')
        require(all('docs/RIDGE-STREAM.md#models' in r[3]
                    and 'docs/PRIORITY.md#ridge-stream' in r[5] for r in cells),
                f'{path} missing transfer restrictions for online prefixes')
        require({f'docs/SPARSE-STREAM.md#{label}' for label in
                 ('result', 'history', 'index', 'stars', 'trade', 'hosts', 'lower', 'scope')}
                <= set(all_links) and {'#sparse-stream', 'THEOREMS.md#sparse-stream',
                    'docs/PRIORITY.md#sparse-stream', 'scripts/sparse_stream.py',
                    'scripts/sparse_hosts.py', 'scripts/check_sparse_stream.py'} <= set(all_links)
                and {f'Lean/Incidence/Sparse{mod}.lean' for mod in
                     ('History', 'Mask', 'Stars', 'Middle', 'Ice', 'Matrix', 'Budget')}
                <= set(all_links), f'{path} missing bounded edit evidence')
        require(all('docs/SPARSE-STREAM.md#' in r[3]
                    and 'docs/SPARSE-STREAM.md#trade' in r[4]
                    and 'docs/PRIORITY.md#sparse-stream' in r[5] for r in cells),
                f'{path} missing edit history links in the Clique matrix')
        require({f'docs/TREE-PROBES.md#{label}' for label in
                 ('result', 'upper', 'lower', 'graph', 'rows', 'scope')}
                <= set(all_links) and {'#tree-probes', 'THEOREMS.md#tree-probes',
                    'docs/PRIORITY.md#tree-probes', 'scripts/tree_probes.py',
                    'scripts/three_readouts.py', 'scripts/check_tree_probes.py'} <= set(all_links)
                and {f'Lean/Incidence/Probe{mod}.lean' for mod in
                     ('Ranks', 'Count', 'Blocks', 'Faces', 'Rows')} <= set(all_links),
                f'{path} missing evidence for the three tree readouts')
        require({f'docs/MIXED-PORTS.md#{label}' for label in
                 ('result', 'cover', 'blocks', 'switch', 'parallel', 'online', 'pair', 'scope')}
                <= set(all_links) and {'#mixed-ports', 'THEOREMS.md#mixed-ports',
                    'docs/PRIORITY.md#mixed-ports', 'scripts/mixed_ports.py',
                    'scripts/mixed_wires.py', 'scripts/two_core_stream.py',
                    'scripts/check_mixed_ports.py'} <= set(all_links)
                and {f'Lean/Incidence/Mixed{mod}.lean' for mod in
                     ('Cover', 'Block', 'Reach', 'Hull')} <= set(all_links),
                f'{path} missing evidence for mixed ports')
        require({f'docs/TYPE-KERNEL.md#{label}' for label in
                 ('result', 'trim', 'half', 'upper', 'lower', 'wires', 'clique', 'scope')}
                <= set(all_links) and {'#type-kernel', 'THEOREMS.md#type-kernel',
                    'docs/PRIORITY.md#type-kernel', 'scripts/type_kernel.py',
                    'scripts/kernel_wires.py', 'scripts/check_type_kernel.py'} <= set(all_links)
                and {f'Lean/Incidence/Kernel{mod}.lean' for mod in
                     ('Peel', 'Cut', 'Entry', 'Gate')} <= set(all_links),
                f'{path} missing evidence for connected type graphs')
        require({f'docs/STAR-QUOTAS.md#{label}' for label in
                 ('result', 'projection', 'half', 'upper', 'lower', 'parallel', 'clique', 'scope')}
                <= set(all_links) and {'#star-quotas', 'THEOREMS.md#star-quotas',
                    'docs/PRIORITY.md#star-quotas', 'scripts/star_quotas.py',
                    'scripts/check_star_quotas.py'} <= set(all_links)
                and {f'Lean/Incidence/Star{mod}.lean' for mod in
                     ('Layers', 'Edit', 'Cache', 'Trace')} <= set(all_links),
                f'{path} missing evidence for incidence stars')
        require({f'docs/PORT-STATES.md#{label}' for label in
                 ('result', 'example', 'upper', 'gates', 'clique', 'online', 'transfer', 'scope')}
                <= set(all_links) and {'#port-states', 'THEOREMS.md#port-states',
                    'docs/PRIORITY.md#port-states', 'scripts/port_states.py',
                    'scripts/check_port_states.py'} <= set(all_links)
                and {f'Lean/Incidence/Port{mod}.lean' for mod in
                     ('Messages', 'Depth', 'Shape', 'Witness')} <= set(all_links),
                f'{path} missing evidence for port states')
        require({f'docs/MUTUAL.md#{label}' for label in
                 ('result', 'walk', 'gates', 'gap', 'online', 'scope')} <= set(all_links)
                and {'#mutual', 'THEOREMS.md#mutual', 'docs/PRIORITY.md#mutual',
                     'scripts/mutual_support.py', 'scripts/check_mutual_support.py'} <= set(all_links)
                and {f'Lean/Incidence/Mutual{mod}.lean' for mod in
                     ('Support', 'Edit', 'Gap', 'Matrix')} <= set(all_links),
                f'{path} missing mutual support evidence')
        require({f'docs/QUOTA-FLOW.md#{label}' for label in
                 ('result', 'example', 'upper', 'circuit', 'online', 'forest', 'lower', 'ports', 'rank', 'scope')}
                <= set(all_links) and {'#quota-flow', 'THEOREMS.md#quota-flow',
                    'docs/PRIORITY.md#quota-flow', 'scripts/quota_flow.py',
                    'scripts/check_quota_flow.py'} <= set(all_links)
                and {f'Lean/Incidence/Quota{mod}.lean' for mod in
                     ('Cuts', 'Update', 'Forest', 'Ports', 'Gate')} <= set(all_links),
                f'{path} missing quota classification evidence')
        require({f'docs/PEER-LAYERS.md#{label}' for label in
                 ('result', 'graph', 'bound', 'family', 'parallel', 'matrix', 'cost', 'scope')}
                <= set(all_links) and {'#peer-layers', 'THEOREMS.md#peer-layers',
                    'docs/PRIORITY.md#peer-layers', 'scripts/peer_layers.py',
                    'scripts/check_peer_layers.py'} <= set(all_links)
                and {f'Lean/Incidence/Peer{mod}.lean' for mod in
                     ('Support', 'Layers', 'Quota', 'Matrix')} <= set(all_links),
                f'{path} missing parallel and online proofs')
        require({f'docs/TOTAL-QUOTA.md#{label}' for label in
                 ('result', 'upper', 'cap', 'point', 'event', 'online', 'scope')}
                <= set(all_links) and {'#total-quota', 'THEOREMS.md#total-quota',
                    'docs/PRIORITY.md#total-quota', 'scripts/total_quota.py',
                    'scripts/check_total_quota.py'} <= set(all_links)
                and {f'Lean/Incidence/{mod}.lean' for mod in
                     ('RecipeCap', 'TotalBand', 'TotalBridge')} <= set(all_links),
                f'{path} missing total quota proofs')
        require({f'docs/COVER-FAMILY.md#{label}' for label in
                 ('result', 'matching', 'probe', 'switch', 'exhaust', 'star', 'online', 'scope')}
                <= set(all_links) and {'#cover-family', 'THEOREMS.md#cover-family',
                    'docs/PRIORITY.md#cover-family', 'scripts/cover_family.py',
                    'scripts/check_cover_family.py'} <= set(all_links)
                and {f'Lean/Incidence/Cover{mod}.lean' for mod in
                     ('Family', 'Probe', 'Pad', 'Matching', 'Star')} <= set(all_links),
                f'{path} missing overlapping quota proofs')
        require({f'docs/ROLE-PRODUCT.md#{label}' for label in
                 ('result', 'graph', 'switch', 'xor', 'circuit', 'online', 'lift', 'scope')}
                <= set(all_links) and {'#role-product', 'THEOREMS.md#role-product',
                    'docs/PRIORITY.md#role-product', 'scripts/role_product.py',
                    'scripts/check_role_product.py'} <= set(all_links)
                and {f'Lean/Incidence/{mod}.lean' for mod in
                     ('RoleBridge', 'RoleParity', 'ParityStar')} <= evidence,
                f'{path} missing exclusive quota proofs')
        require({f'docs/EVENT-INDEX.md#{label}' for label in
                 ('result', 'link', 'query', 'trace', 'key', 'algorithm', 'lower', 'scope')}
                <= set(all_links) and {'#event-index', 'THEOREMS.md#event-index',
                    'docs/PRIORITY.md#index', 'scripts/event_index.py',
                    'scripts/check_event_index.py'} <= set(all_links)
                and {f'Lean/Incidence/Event{mod}.lean' for mod in
                     ('Rollback', 'History', 'Band', 'Stream')} <= set(all_links),
                f'{path} missing event index proofs')
        require({f'docs/EVENT-PRODUCT.md#{label}' for label in
                 ('result', 'transfer', 'local', 'terminal', 'grid', 'cost', 'parallel', 'scope')}
                <= set(all_links) and {'#event-product', 'THEOREMS.md#event-product',
                    'docs/PRIORITY.md#events', 'scripts/event_product.py',
                    'scripts/check_event_product.py'} <= set(all_links)
                and {'Lean/Incidence/EventStar.lean', 'Lean/Incidence/EventGate.lean'} <= evidence,
                f'{path} missing full event triple results')
        require({f'docs/FROZEN-PRODUCT.md#{label}' for label in
                 ('result', 'upper', 'grid', 'switch', 'unit', 'cost', 'scope')}
                <= set(all_links) and {'#frozen-product', 'THEOREMS.md#frozen-product',
                    'scripts/frozen_product.py', 'scripts/check_frozen_product.py'} <= set(all_links)
                and {f'Lean/Incidence/{module}.lean' for module in
                     ('SplitHub', 'UnitSwitch', 'FrozenSwitch')} <= evidence,
                f'{path} missing fixed graph history proofs')
        require({'docs/PRIORITY.md', *(f'docs/PRIORITY.md#{a}' for a in
                 ('framework', 'paper', 'online', 'process'))} <= set(all_links),
                f'{path} missing claim comparisons')
        require({f'docs/PAIR-CLASSES.md#{label}' for label in
                 ('result', 'first', 'link', 'walk', 'fork', 'feedback', 'frozen', 'matrix', 'scope')}
                <= set(all_links) and {'#pair-classes', 'THEOREMS.md#pair-classes',
                    'scripts/pair_classes.py', 'scripts/check_pair_classes.py'} <= set(all_links)
                and {f'Lean/Incidence/{module}.lean' for module in
                     ('FirstRise', 'PairLift', 'PairClass', 'PairWalk', 'PairRelay', 'PairShadow')} <= evidence,
                f'{path} missing frozen graph proofs')
        pair = spotlight.split('<a name="pair-classes"></a>', 1)[1].split('<a name="rooted"></a>', 1)[0]
        classes = [row.split('|')[2].strip().split()[0].split('-')[0]
                   for row in pair.splitlines() if row.startswith('| ')][1:]
        require(classes == ['P', 'NL', 'L', '恒否' if path.name == 'README.zh.md' else 'Always'],
                f'{path} invalid frozen graph classes')
        require({f'docs/ROOTED.md#{label}' for label in
                 ('result', 'reduce', 'pin', 'host', 'hard', 'budget', 'time', 'scope')}
                <= set(all_links) and {'#rooted', 'THEOREMS.md#rooted',
                    'scripts/rooted.py', 'scripts/check_rooted.py'} <= set(all_links)
                and {f'Lean/Incidence/Root{module}.lean' for module in
                     ('Peel', 'Slice', 'Wire', 'Budget')} <= evidence,
                f'{path} missing receiver rule proofs')
        rooted = spotlight.split('<a name="rooted"></a>', 1)[1].split('<a name="time-keys"></a>', 1)[0]
        cells = [row.split('|')[2:4] for row in rooted.splitlines() if row.startswith('| ')][1:]
        require([[re.findall(r'NL|AC⁰|P|Always no|恒否', c) for c in r] for r in cells] ==
                [[['AC⁰'], ['AC⁰']], [['NL'], ['NL']],
                 [['P'], ['恒否' if path.name == 'README.zh.md' else 'Always no']]],
                f'{path} invalid receiver table')
        require({f'docs/TIME-KEYS.md#{label}' for label in
                 ('result', 'link', 'chain', 'fork', 'clock', 'matrix', 'roles', 'online', 'scope')}
                <= set(all_links) and {'#time-keys', 'THEOREMS.md#time-keys',
                    'scripts/time_keys.py', 'scripts/check_time_keys.py'} <= set(all_links)
                and {'Lean/Incidence/EventLink.lean', 'Lean/Incidence/KeyChain.lean',
                     'Lean/Temporal/SlotClock.lean', 'Lean/Temporal/PortWalk.lean',
                     'Lean/Temporal/RoleTile.lean'} <= evidence,
                f'{path} missing type classification proofs')
        types = spotlight.split('<a name="time-keys"></a>', 1)[1].split('<a name="tag-channels"></a>', 1)[0]
        results = [row.split('|')[2] for row in types.splitlines() if row.startswith('| ')][1:]
        require([re.findall(r'NL|L|AC⁰|P', cell) for cell in results]
                == [['L'], ['L'], ['NL'], ['L', 'NL'], ['AC⁰', 'P']],
                f'{path} invalid triangle compatibility classifications')
        require({f'docs/TAG-CHANNELS.md#{name}' for name in
                 ('result', 'copy', 'anchor', 'cone', 'gates', 'stream', 'higher', 'low', 'remote', 'scope')}
                <= set(all_links) and {f'docs/ROLE-CONE.md#{name}' for name in
                ('result', 'projection', 'gates', 'table', 'online', 'scope')} <= set(all_links)
                and {'#tag-channels', 'THEOREMS.md#tag-channels', 'THEOREMS.md#role-cone',
                     'scripts/check_tag_channels.py', 'scripts/check_role_cone.py'} <= set(all_links)
                and {f'Lean/Incidence/{n}.lean' for n in
                     ('TagOrbit', 'TagCone', 'TagWalk', 'TagWire', 'RoleCone')} <= evidence,
                f'{path} missing tag or role projections')
        section = spotlight.split('<a name="tag-channels"></a>', 1)[1].split('<a name="rank-transfer"></a>', 1)[0]
        data = [row.split('|')[2:4] for row in section.splitlines() if row.startswith('| ')][1:]
        require([[item.strip().split('-')[0].split()[0] for item in row] for row in data]
                == [['L', 'P'], ['NL', 'P'], ['P', 'P'], ['P', 'P'], ['P', 'P']],
                f'{path} incorrect one-peer classifications')
        require({f'docs/FROZEN-RANK.md#{name}' for name in
                 ('result', 'index', 'dense', 'grow', 'lift', 'guards', 'lower', 'peel', 'scope')}
                <= set(all_links) and {'#rank-transfer', 'THEOREMS.md#rank-transfer',
                'scripts/frozen_rank.py', 'scripts/check_frozen_rank.py'} <= set(all_links)
                and {'Lean/Incidence/FrozenSlots.lean', 'Lean/Incidence/AnchorSpectrum.lean'} <= evidence,
                f'{path} missing rank projection evidence')
        require({f'docs/CORE-CHANNELS.md#{name}' for name in
                 ('result', 'one', 'scalar', 'ports', 'typed', 'static', 'profiles', 'online',
                  'time', 'parallel', 'two', 'scope')} <= set(all_links)
                and {'#channels', 'THEOREMS.md#channels', 'scripts/check_demand_cycle.py',
                     'scripts/check_star_window.py', 'scripts/check_scalar_ports.py',
                     'scripts/demand_cycle.py', 'scripts/star_window.py'} <= set(all_links)
                and {'Lean/Incidence/DemandCycle.lean', 'Lean/Incidence/StarWindow.lean'} <= evidence,
                f'{path} missing Core channel evidence')
        require({f'docs/PATH-MATRIX.md#{name}' for name in
                 ('result', 'proof', 'peel', 'core', 'birth', 'freeze', 'scope')} <= set(all_links)
                and {'#oracle', 'THEOREMS.md#oracle', 'scripts/check_path_matrix.py'} <= set(all_links),
                f'{path} missing path matrix evidence')
        require({f'Lean/Incidence/{name}.lean' for name in
                 ('PathPeel', 'PathGain', 'ProbeSnapshot')} <= evidence
                and {f'docs/PATH-PEEL.md#{name}' for name in
                     ('result', 'tree', 'cone', 'guard', 'signal', 'all', 'snapshot', 'zero', 'scope')}
                <= set(all_links) and {'#path', 'THEOREMS.md#path', 'scripts/path_index.py',
                                       'scripts/check_path_index.py'} <= set(all_links),
                f'{path} missing all-rank evidence')
        require({f'Lean/Incidence/Frozen{name}.lean' for name in
                 ('Order', 'Pattern', 'Spectrum')} <= evidence
                and {f'docs/FROZEN-ORDER.md#{name}' for name in
                     ('result', 'reserve', 'cut', 'index', 'separate', 'zero', 'hub', 'growth', 'models', 'audit')}
                <= set(all_links) and {'#order', 'THEOREMS.md#order', 'scripts/check_frozen_order.py'}
                <= set(all_links), f'{path} missing higher support evidence')
        require({'Lean/Incidence/FrozenDense.lean', 'Lean/Incidence/FrozenFlag.lean',
                 'docs/FROZEN-FLAG.md#lower', 'docs/FROZEN-FLAG.md#dense',
                 'docs/FROZEN-FLAG.md#index'} <= evidence
                and {'#flag', 'THEOREMS.md#flag', 'scripts/frozen_flag.py',
                     'scripts/check_frozen_flag.py', 'docs/FROZEN-FLAG.md#models',
                     'docs/FROZEN-FLAG.md#audit'} <= set(all_links),
                f'{path} missing frozen birth proofs')
        require({f'Lean/Incidence/Link{name}.lean' for name in
                 ('Copy', 'Rows', 'Kernel', 'Query', 'Lift', 'Peel', 'Fibre', 'Matrix')} <= evidence
                and {f'docs/LINK-INDEX.md#{s}' for s in
                ('result', 'link', 'rows', 'peel', 'height', 'matrix', 'freeze', 'rectangle',
                 'models', 'rates', 'audit')} <= set(all_links)
                and {'#links', 'THEOREMS.md#links', 'scripts/link_index.py',
                     'scripts/check_link_index.py'} <= set(all_links),
                f'{path} missing birth-index proofs')
        require({f'Lean/Incidence/{name}.lean' for name in
                 ('TwinBirth', 'TwinLocal', 'TwinProduct', 'TwinCache', 'WingHistory', 'TwinThreshold', 'StarHistory')}
                <= evidence and {f'docs/TWIN-STREAM.md#{s}' for s in
                ('result', 'copy', 'matrix', 'wing', 'star', 'transfer', 'gates', 'cost', 'low', 'birth', 'audit')}
                <= set(all_links) and {'#stream', 'THEOREMS.md#stream', 'scripts/twin_stream.py',
                'scripts/check_twin_stream.py'} <= set(all_links), f'{path} missing online twin evidence')
        require({f'Lean/Incidence/{name}.lean' for name in
                 ('PinRead', 'TwinWing', 'TwinWingRaw', 'LostIndex', 'TwinSink')} <= evidence
                and {f'docs/PINS.md#{section}' for section in
                     ('result', 'pin', 'wing', 'ports', 'intersection', 'switch', 'tables', 'directed', 'audit')}
                <= set(all_links)
                and {'#pins', 'THEOREMS.md#pins', 'scripts/check_pins.py'} <= set(all_links),
                f'{path} missing full-decomposition comparisons or audit scope')
        require({f'Lean/Incidence/Clone{name}.lean' for name in
                 ('Support', 'Core', 'Cone', 'Flow', 'Facet')} <= evidence
                and {f'docs/CLONES.md#{section}' for section in
                     ('result', 'cover', 'models', 'sharp', 'read', 'core', 'raw', 'cone', 'flow', 'facets', 'audit')}
                <= set(all_links)
                and {'#clones', 'THEOREMS.md#clones', 'scripts/check_clones.py'} <= set(all_links),
                f'{path} missing twin thresholds, full-label separation or proof scope')
        require({'Lean/Incidence/RowKeys.lean'} | {f'Lean/Incidence/Tag{name}.lean' for name in
                 ('Product', 'Cut', 'Host', 'Budget', 'Sharp', 'Twin', 'Copy', 'Lookup', 'Lift', 'Count', 'Partner')}
                <= evidence
                and {f'docs/TAGGED.md#{section}' for section in
                     ('result', 'read', 'partner', 'product', 'budget', 'hard', 'online', 'audit')} <= set(all_links)
                and {'#tags', 'THEOREMS.md#tags', 'scripts/tag_index.py',
                     'scripts/check_tagged.py'} <= set(all_links),
                f'{path} missing keyed product, substitution, index or sharpness results')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('Thin', 'Adjoin', 'Insert', 'Global', 'Oriented', 'Budget', 'Joint')} <= evidence
                and {f'docs/FACE-LIFT.md#{section}' for section in ('star', 'host', 'models')} <= evidence
                and {'#lift', 'THEOREMS.md#lift', 'docs/FACE-LIFT.md#result',
                     'docs/FACE-LIFT.md#scope', 'scripts/check_face_lift.py'} <= set(all_links),
                f'{path} missing the local-to-global theorem or physical update checks')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('EighteenWidth', 'Band', 'Middle', 'TwentyOne', 'Paley',
                  'Integer', 'Series', 'ThreeLevels')} <= evidence
                and {f'docs/FACE-LEVELS.md#{section}' for section in
                     ('middle', 'uniform', 'host', 'audit')} <= evidence
                and {'#levels', 'THEOREMS.md#levels', 'docs/FACE-LEVELS.md#result',
                     'docs/FACE-LEVELS.md#rate', 'scripts/check_face_series.py'} <= set(all_links),
                f'{path} missing three-rank thresholds or directed product bounds')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('Mean', 'Weight', 'Returns', 'Volume', 'Swaps', 'Complete', 'Layers',
                  'Slot', 'Route', 'Charge', 'Double', 'Reveal', 'Order', 'Ridge', 'DirectedRate')}
                <= evidence
                and {f'docs/FACE-SWAPS.md#{section}' for section in
                     ('lower', 'rigid', 'build', 'directed')} <= evidence
                and {'#swaps', 'THEOREMS.md#swaps', 'docs/FACE-SWAPS.md#result',
                     'docs/FACE-SWAPS.md#cost', 'scripts/check_face_swaps.py'} <= set(all_links),
                f'{path} missing exchange proof or directed rate')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('Capacity', 'Ternary', 'Tight', 'Fork', 'Period')} <= evidence
                and {'docs/FACE-PERIOD.md#blocks', 'docs/FACE-PERIOD.md#induction'} <= evidence
                and {'THEOREMS.md#period', 'docs/FACE-PERIOD.md#result',
                     'docs/FACE-PERIOD.md#cost', 'scripts/check_face_period.py'} <= set(all_links),
                f'{path} missing growth by width or odd-depth proof')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('Shortage', 'Isolated', 'ProfileCore', 'Onset')} <= evidence
                and {'docs/FACE-PROFILE.md#cycles', 'docs/FACE-PROFILE.md#reduce',
                     'docs/FACE-PROFILE.md#onset'} <= evidence
                and {'#profile', 'THEOREMS.md#profile', 'Lean/Incidence/FacePentagons.lean',
                     'docs/FACE-PROFILE.md#separation', 'docs/FACE-PROFILE.md#result',
                     'docs/FACE-PROFILE.md#audit', 'scripts/check_face_profile.py'} <= set(all_links),
                f'{path} missing bounded profile reduction or two-pentagon example')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('Balance', 'One', 'LocalDensity', 'TwoExtra', 'Conflict', 'Private',
                  'Scarce', 'FacetGrowth', 'Select', 'Touch', 'Residue', 'Eventual')} <= evidence
                and {'docs/FACE-GROWTH.md#scarce', 'docs/FACE-GROWTH.md#groups',
                     'docs/FACE-GROWTH.md#kernel', 'docs/FACE-BALANCE.md#exchange',
                     'docs/FACE-BALANCE.md#two'} <= evidence
                and {'THEOREMS.md#growth', 'THEOREMS.md#balance', 'docs/FACE-GROWTH.md#closed',
                     'docs/FACE-GROWTH.md#audit', 'scripts/check_face_growth.py'} <= set(all_links),
                f'{path} missing ordinary growth or balance proofs')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('Slice', 'Mass', 'Front', 'ShadowSize', 'Complete', 'Spread', 'Binomial',
                  'Pack', 'Compress', 'Packing', 'RowCheck', 'Omissions',
                  'Sides', 'Orientation', 'CycleHost', 'Cyclic')}
                <= evidence
                and {f'docs/FACE-PACKING.md#{section}' for section in
                     ('count', 'rigid', 'packing', 'examples', 'models')} <= evidence
                and {'THEOREMS.md#packing', 'docs/FACE-PACKING.md#cost',
                     'scripts/check_face_packing.py'} <= set(all_links),
                f'{path} missing packing or orientation proofs')
        require({'Lean/Incidence/FaceSeven.lean', 'docs/FACE-FOUR.md#gap',
                 'docs/FACE-FOUR.md#result', 'docs/FACE-FOUR.md#seven',
                 'THEOREMS.md#four'} <= evidence,
                f'{path} missing support-four model separation')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('Slope', 'Jump', 'Pairing', 'Parity', 'Square',
                  'Blocks', 'Build', 'Ring', 'Cycles', 'Exact')}
                <= evidence
                and {'docs/FACE-JUMP.md#result', 'docs/FACE-JUMP.md#parity',
                     'docs/FACE-JUMP.md#plane', 'docs/FACE-JUMP.md#cost',
                     'THEOREMS.md#jump', 'scripts/check_face_jump.py'} <= set(all_links),
                f'{path} missing width threshold proofs')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('Rate', 'Rows', 'Cluster', 'Components', 'Three',
                  'Link', 'Recode', 'Width', 'WidthPort')} <= evidence
                and {'docs/FACE-COMPONENTS.md#lean', 'docs/FACE-WIDTH.md#audit'} <= evidence
                and {'docs/FACE-WIDTH.md#transfer', 'docs/FACE-WIDTH.md#test',
                     'docs/FACE-WIDTH.md#cost', 'scripts/check_face_width.py',
                     'THEOREMS.md#width'} <= set(all_links), f'{path} missing link-width results')
        require({f'Lean/Incidence/Face{name}.lean' for name in
                 ('Deficit', 'Critical', 'Mix', 'Columns', 'Eighteen', 'Odd')} <= evidence
                and {'scripts/check_face_odd.py', 'docs/FACE-CRITICAL.md#result',
                     'docs/FACE-ODD.md#columns', 'THEOREMS.md#critical', 'THEOREMS.md#odd'}
                <= evidence and {'THEOREMS.md#components', 'docs/FACE-COMPONENTS.md#count'}
                <= set(all_links), f'{path} missing support-three proof links')
        require({'Lean/Incidence/FaceAnchor.lean', 'Lean/Incidence/FaceLocal.lean',
                 'Lean/Incidence/FaceTriple.lean', 'Lean/Incidence/FaceHistory.lean',
                 'scripts/check_face_anchor.py', 'scripts/check_face_history.py',
                 'scripts/check_face_thresholds.py',
                 'docs/FACE-HISTORY.md#host', 'docs/FACE-HISTORY.md#mask'} <= set(all_links)
                and {'THEOREMS.md#anchor', 'THEOREMS.md#history', 'docs/FACE-ANCHOR.md#cut',
                     'docs/FACE-ANCHOR.md#three', 'docs/FACE-HISTORY.md#lower'}
                <= {url for row in matrix for url in row}, f'{path} missing anchored models')
        require({'Lean/Incidence/FaceCube.lean', 'Lean/Incidence/FaceDyadic.lean',
                 'Lean/Incidence/FaceKernel.lean', 'scripts/check_face_cube.py',
                 'scripts/check_face_kernel.py', 'docs/FACE-CUBE.md#cost'} <= set(all_links)
                and {'THEOREMS.md#cube', 'THEOREMS.md#kernel', 'docs/FACE-CUBE.md#proof',
                     'docs/FACE-CUBE.md#three', 'docs/FACE-KERNEL.md#result',
                     'docs/FACE-KERNEL.md#formula'} <= {url for row in matrix for url in row},
                f'{path} missing promotion thresholds')
        require({'THEOREMS.md#rank-cap', 'Lean/Enumeration/RankJoin.lean',
                 'Lean/Enumeration/RankCharge.lean', 'Lean/Enumeration/StarBatch.lean',
                 'Lean/Enumeration/KnownGap.lean', 'Lean/Enumeration/DefectRegion.lean',
                 'scripts/check_rank_cap.py', 'scripts/check_star_batch.py',
                 'scripts/check_constant_cap.py', 'scripts/check_defect_delta.py',
                 'docs/RANK-CAP.md#split', 'docs/EDIT-DEGREE.md#charge'} <= set(all_links)
                and {'docs/RANK-CAP.md#result', 'docs/EDIT-DEGREE.md#upper',
                     'docs/EDIT-DEGREE.md#fixed', 'docs/EDIT-DEGREE.md#star',
                     'docs/KNOWN-GAP.md#static', 'docs/KNOWN-GAP.md#defect'}
                <= {url for row in matrix for url in row}, f'{path} missing rank and defect proofs')
        require({'THEOREMS.md#net-route', 'Lean/Enumeration/NetRoute.lean',
                 'Lean/Enumeration/NetRegion.lean', 'Lean/Enumeration/NetSpan.lean',
                 'Lean/Enumeration/NetMerge.lean', 'Lean/Enumeration/SunBatch.lean',
                 'scripts/net_cap.py', 'scripts/check_net_route.py', 'scripts/check_sun_batch.py',
                 'docs/SUN-BATCH.md#freeze', 'docs/SUN-BATCH.md#cover'} <= set(all_links)
                and {'docs/NET-ROUTE.md#criterion', 'docs/NET-ROUTE.md#walk',
                     'docs/NET-ROUTE.md#time', 'docs/NET-CAP.md#rows', 'docs/NET-CAP.md#split',
                     'docs/NET-CAP.md#pivot', 'docs/NET-CAP.md#apply', 'docs/SUN-BATCH.md#sat'}
                <= {url for row in matrix for url in row}, f'{path} missing net enumeration evidence')
        require({'THEOREMS.md#slide', 'THEOREMS.md#batch-cap', 'docs/SLIDE.md#result',
                 'docs/BATCH-CAP.md#upper', 'docs/BATCH-CAP.md#star', 'docs/BATCH-CAP.md#tight',
                 'Lean/Incidence/BandPeel.lean', 'Lean/Incidence/BatchCap.lean',
                 'Lean/Temporal/SlideClock.lean', 'scripts/check_batch_cap.py', 'scripts/check_slide.py',
                 'scripts/check_slide_core.py', 'scripts/check_band_peel.py'} <= set(all_links)
                and {'docs/SLIDE.md#band', 'docs/SLIDE.md#queue', 'docs/SLIDE.md#proof',
                     'docs/SLIDE-CORE.md#two', 'docs/SLIDE-CORE.md#gate'} <=
                {url for row in matrix for url in row}, f'{path} missing sliding windows or sign batches')
        require({'THEOREMS.md#exchange', 'docs/EXCHANGE.md#result', 'docs/EXCHANGE.md#host',
                 'docs/EXCHANGE.md#cost', 'docs/EXCHANGE.md#audit', 'scripts/check_exchange.py',
                 'Lean/Incidence/Exchange.lean', 'Lean/Incidence/LiteralSwitch.lean'} <= set(all_links)
                and {'docs/EXCHANGE.md#test', 'docs/EXCHANGE.md#signed', 'docs/EXCHANGE.md#three',
                     'docs/EXCHANGE.md#time', 'docs/EXCHANGE.md#probe'} <=
                {url for row in matrix for url in row}, f'{path} missing exchange theorems')
        require({'docs/KEYED.md#port', 'Lean/Incidence/KeyedPort.lean',
                 'THEOREMS.md#part-link', 'docs/PART-LINK.md#gap', 'docs/PART-LINK.md#examples'} <= set(all_links),
                f'{path} missing general port test or examples')
        require({'THEOREMS.md#quota', 'docs/QUOTA.md#result', 'docs/QUOTA.md#test',
                 'docs/QUOTA.md#vertex', 'docs/QUOTA.md#cost', 'docs/QUOTA.md#isolate',
                 'docs/QUOTA-COUNT.md#jump', 'docs/QUOTA-COUNT.md#star',
                 'Lean/Incidence/KeyedDeficit.lean', 'Lean/Incidence/QuotaTransfer.lean',
                 'Lean/Multipartite/QuotaCone.lean', 'Lean/Multipartite/QuotaBlock.lean',
                 'scripts/check_quota_cone.py', 'scripts/check_quota_hosts.py',
                 'scripts/check_quota_star.py'} <= set(all_links),
                f'{path} missing quota classification or tests')
        require({'THEOREMS.md#gap', 'docs/GAP.md#cover', 'docs/GAP.md#freeze',
                 'docs/GAP.md#three', 'docs/GAP.md#cost', 'docs/GAP-SHORT.md#cycle',
                 'Lean/Multipartite/PartGap.lean', 'Lean/Multipartite/GapCore.lean',
                 'Lean/Multipartite/GapQuota.lean', 'Lean/Multipartite/GapStar.lean',
                 'scripts/check_part_gap.py', 'scripts/check_gap_core.py',
                 'scripts/check_gap_budget.py'} <= set(all_links),
                f'{path} missing unit demand theorem or witnesses')
        require({'Lean/Incidence/LocalFlag.lean', 'docs/PART-LINK.md#transfer',
                 'scripts/check_local_flag.py', 'docs/PART-LINK.md#test', 'docs/PART-LINK.md#host',
                 'docs/PART-LINK.md#rigid', 'docs/PART-LINK.md#isolate',
                 'docs/PART-LINK.md#cost', 'Lean/Multipartite/PartLink.lean',
                 'Lean/Multipartite/PartRigid.lean', 'scripts/check_part_link.py'}
                <= {url for row in matrix for url in row}, f'{path} missing high-rank budgets')
        require({'docs/PART-BUDGET.md#count', 'docs/PART-BUDGET.md#switch',
                 'docs/PART-BUDGET.md#freeze', 'scripts/check_part_budget.py',
                 'Lean/Multipartite/PartBudget.lean', 'Lean/Multipartite/PartProduct.lean',
                 'Lean/Multipartite/PartShield.lean', 'Lean/Multipartite/PartStrip.lean'}
                <= {url for row in matrix for url in row}, f'{path} missing multipartite isolation')
        require({'docs/KEYED.md#compiler', 'docs/ONE-BIRTH.md#host', 'docs/ONE-BIRTH.md#online',
                 'Lean/Incidence/Keyed.lean', 'Lean/Multipartite/PartFaces.lean'}
                <= {url for row in matrix for url in row}, f'{path} missing one-birth proof links')
        require({'docs/HUBS.md#host', 'docs/HUB-ONLINE.md#table', 'docs/HUB-TRANSFER.md#directed',
                 'Lean/Peeling/HubTruss.lean', 'Lean/Peeling/ThreeHub.lean',
                 'Lean/Peeling/HubOrientation.lean'} <= {url for row in matrix for url in row},
                f'{path} missing triangle transversal proof links')
        require({'docs/FACE-BRANCH.md#host', 'docs/FACE-BRANCH.md#cost',
                 'Lean/Incidence/FaceBranch.lean', 'scripts/check_face_branch.py',
                 'scripts/check_face_port.py', 'docs/HUB-ONLINE.md#history',
                 'Lean/Peeling/HubHistory.lean', 'scripts/check_hub_history.py'}
                <= {url for row in matrix for url in row}, f'{path} missing rank or history evidence')
        require(r'\beta=(b+1)^u(a+1)' in spotlight, f'{path} missing unpartitioned threshold')
        require({'docs/RANK-ISOLATION.md#shadow', 'docs/RANK-ISOLATION.md#profile',
                 'docs/RANK-ISOLATION.md#freeze', 'Lean/Incidence/FaceShadow.lean',
                 'Lean/Incidence/FaceProduct.lean', 'Lean/Incidence/FaceGuard.lean',
                 'scripts/check_face_shadow.py', 'docs/FACE-COPIES.md#drop',
                 'docs/FACE-COPIES.md#compression', 'docs/FACE-COPIES.md#port',
                 'Lean/Incidence/FaceCopies.lean', 'Lean/Incidence/FaceReplica.lean',
                 'scripts/check_face_copies.py'} <= {url for row in matrix for url in row},
                f'{path} missing rank isolation evidence')
        require(len(matrix) >= 17, f'{path} missing contribution rows')
        for family in ('core', 'truss', 'clique'):
            part = body.split(f'<a name="{family}"></a>', 1)[1].split('<a name=', 1)[0]
            rows = [r for r in part.splitlines() if r.startswith('|')][2:]
            require(len(rows) == 7, f'{path} expected seven rows in {family}')
            for row in rows:
                cells = row.strip('|').split('|')
                require(len(cells) == 5, f'{path} invalid matrix row {row}')
                section = {'core': 'core', 'truss': 'peel', 'clique': 'birth'}[family]
                require(f'docs/PATH-MATRIX.md#{section}' in cells[2],
                        f'{path} missing dynamic transfer in {row}')
                for cell in cells[1:]:
                    targets = links(path, cell, refs)
                    require(targets, f'{path} missing proof or reference in {cell}')
                    matrix.append(targets)
        counts = ((ROOT/'Audit.lean').read_text().count('#print axioms '),
                  (ROOT/'lakefile.toml').read_text().count('[[lean_lib]]'))
        require(all(str(n) in body for n in counts), f'{path} stale build counts {counts}')
    return all_links, matrix


def query_bounds(path):
    rows = [line for line in path.read_text().splitlines()
            if line.startswith('| ') and line.endswith(' |') and line.count('|') == 7
            and line.rsplit('|', 2)[1].strip().startswith('$B')]
    return [tuple(cell.strip() for cell in row.strip('|').split('|')[1:]) for row in rows]


def stream_bounds(path):
    rows = [line for line in path.read_text().splitlines()
            if line.startswith('| [') and line.count('|') == 4 and line.endswith('$ |')
            and ('TWIN-STREAM.md#' in line or path.name == 'TWIN-STREAM.md')]
    return [(row.split('#', 1)[1].split(')')[0], *row.split('|')[2:4]) for row in rows]


def main():
    docs = list(ROOT.glob('*.md')) + list(ROOT.glob('*/*.md'))
    entries = {path: check(path) for path in docs if not path.parent.name.startswith('.')}
    # A translation must keep the same claim-to-review mapping.
    reviews = [[re.search(r'docs/PRIORITY.md#([a-z-]+)', line)[1]
                for line in candidate_lines((ROOT / name).read_text(encoding='utf-8'))]
               for name in ('README.md', 'README.zh.md')]
    require(reviews[0] and reviews[0] == reviews[1], 'Bilingual candidate reviews differ')
    for name in ('README.md', 'README.zh.md', 'docs/EVENT-PRODUCT.md'):
        model = name.startswith('docs/')
        first, last = ('result', 'transfer') if model else ('event-product', 'frozen-product')
        table = (ROOT/name).read_text().split(f'<a name="{first}"></a>', 1)[1]
        rows = [row for row in table.split(f'<a name="{last}"></a>', 1)[0].splitlines()
                if row.startswith('| ')][1:]
        counts = [[v.strip(' *').split()[0] for v in row.split('|')[2:4]] for row in rows]
        require(counts == ([['0', '0']] if model else []) + [
            ['$B$', '$B$'], ['0', '0'], ['0', '2'], ['$B-1$', '$B$'], ['$B$', '$B$']],
            f'{name} incorrect online thresholds for event triples')
    for name in ('README.md', 'README.zh.md', 'docs/HIGH-CORE.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="high-core"></a>', 1)[1].split('<a name="star-pair"></a>', 1)[0]
        require(all(k in body for k in (r'm\ge14', '2m-1', '2m-2', '69')),
                f'{name} missing unrestricted edge budgets or size range')
    for name in ('README.md', 'README.zh.md', 'docs/STAR-PAIR.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="star-pair"></a>', 1)[1].split('<a name="causes"></a>', 1)[0]
        classes = {}
        for line in body.splitlines():
            if not re.match(r'^\| \[?[01]{3}', line):
                continue
            label, a, b = line.split('|')[1:4]
            for bits in re.findall('[01]{3}', label):
                require(bits not in classes, f'{name} repeated target {bits}')
                classes[bits] = tuple(v.strip().split()[0].split('-')[0] for v in (a, b))
        yes = '恒真' if name in ('README.zh.md', 'docs/STAR-PAIR.md') else 'Always'
        require(classes == {
            '000': (yes, yes), '001': ('P', 'NP'), '111': ('P', 'NP'),
            '011': ('NP', 'NP'), '101': ('NP', 'NP'),
            **{s: ('NP', r'$\Sigma_2^P$') for s in ('010', '100', '110')}
        }, f'{name} inconsistent full-table classification')
    for name in ('README.md', 'README.zh.md', 'docs/CAUSES.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="causes"></a>', 1)[1].split('<a name="fan"></a>', 1)[0]
        require(all(k in body for k in (r'\Theta_2^P', r'\Pi_2^P', 'coNP', 'OMv',
                                        r'm^{1-\epsilon}', 'AC⁰')),
                f'{name} missing batch recognition or online conditions')
    for name in ('README.md', 'README.zh.md', 'docs/FAN.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="fan"></a>', 1)[1].split('<a name="five"></a>', 1)[0]
        require(all(k in body for k in ('J_1', 'AC⁰', 'OMv', r'1/2-\epsilon', r'D\le2', r'\ell\le4', r'\ell=5', 'D=0')),
                f'{name} missing maximal loss conditions')
    for name in ('README.md', 'README.zh.md', 'docs/SIX.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="six"></a>', 1)[1].split('<a name="five"></a>', 1)[0]
        require(all(k in body for k in ('J_1', 'AC⁰', 'OMv', r'1/2-\epsilon', r'D\le2', r'D\le3', 'D=0')),
                f'{name} missing rank six conditions')
    for name in ('README.md', 'README.zh.md', 'docs/FIVE.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="five"></a>', 1)[1].split('<a name="quiet"></a>', 1)[0]
        require(all(k in body for k in ('J_1', 'AC⁰', 'OMv', r'1/2-\epsilon', r'D\le2', r'D\le3', r'D\ge4')),
                f'{name} missing rank five conditions')
    for name in ('README.md', 'README.zh.md', 'docs/QUIET.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="quiet"></a>', 1)[1].split('<a name="rank-switch"></a>', 1)[0]
        require(all(k in body for k in ('J_1', 'AC⁰', 'OMv', r'1/2-\epsilon', r'p\ge6', r'p\ge7')),
                f'{name} missing global promotion assumptions')
    for name in ('README.md', 'README.zh.md', 'docs/RANK-SWITCH.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="rank-switch"></a>', 1)[1].split('<a name="blend"></a>', 1)[0]
        require(all(k in body for k in ('J_1', 'AC⁰', 'OMv', r'1/2-\epsilon', r'p\ge6', r'p\ge7')),
                f'{name} missing rank switch conditions')
    for name in ('README.md', 'README.zh.md', 'docs/BLEND.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="blend"></a>', 1)[1].split('<a name="tensor-batch"></a>', 1)[0]
        require(all(k in body for k in ('J_T', 'AC⁰', 'OMv', r'1/2-\epsilon', 'p=3', 'T=1')),
                f'{name} missing joint support assumptions')
    for name in ('README.md', 'README.zh.md', 'docs/TENSOR-BATCH.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="tensor-batch"></a>', 1)[1].split('<a name="windows"></a>', 1)[0]
        require(all(k in body for k in ('0.6635', '5p/(5p+8)', 'OMv', 'Uznański', 'Chan')),
                f'{name} missing updates or attribution')
        if not name.startswith('README'):
            require(all(k in body for k in ('3.957', '6000/9043', 'D^2', 'p-2')),
                    f'{name} missing tensor exponent inputs')
    for name in ('README.md', 'README.zh.md', 'docs/WINDOWS.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="windows"></a>', 1)[1].split('<a name="couples"></a>', 1)[0]
        require(all(k in body for k in (r'\min(p,K-1)', r'\log(2N)', r'\bmod 2', 'AC⁰', 'OMv')),
                f'{name} missing count or parity conditions')
        if not name.startswith('README'):
            require(all(k in body for k in ('AC⁰[2]', 'TC⁰', r'N^{1/p-\epsilon}', 'K-3', 'L-2')),
                    f'{name} missing parity proof parameters')
    for name in ('README.md', 'README.zh.md', 'docs/COUPLES.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="couples"></a>', 1)[1].split('<a name="sections"></a>', 1)[0]
        require(all(k in body for k in ('p=3,K=4,d=1', 'c_p', 'h^{p-2}', 'AC⁰', 'OMv', 'OR')),
                f'{name} missing vertex activation conditions')
        if not name.startswith('README'):
            require(all(k in body for k in ('TC⁰', r'N^{1/p-\epsilon}', r'2^{-p^2}', 'k=2')),
                    f'{name} missing matching or host proof parameters')
    for name in ('README.md', 'README.zh.md', 'docs/SECTIONS.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="sections"></a>', 1)[1].split('<a name="fork"></a>', 1)[0]
        require(all(k in body for k in (r'\min(p,K)', r'\min(p,K-1)', 'K=p+1,d=1',
                'c_p', 'h^{p-2}', 'AC⁰')), f'{name} missing section or switch conditions')
        if not name.startswith('README'):
            require(all(k in body for k in ('TC⁰', r'\lambda^{L-1}', r'N^{1/p-\epsilon}',
                    'd^p', 't+1', 'p+t', 'W(E)')), f'{name} missing support proof parameters')
    for name in ('README.md', 'README.zh.md', 'docs/FORK.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="fork"></a>', 1)[1].split('<a name="ridge-stream"></a>', 1)[0]
        require(all(k in body for k in (r'O_{p,K}(d^p)', r'K\le2', 'K=3', 'd=1', 'B>2',
                'OMv', r'N^{1/p-\epsilon}')), f'{name} missing third birth conditions')
        if not name.startswith('README'):
            require(all(k in body for k in ('C+1', 'p+2K', r'\min(p-1,K-2)', 'AC⁰', 'TC⁰',
                    r'N^{2/p-\epsilon}')), f'{name} missing capacity or last read conditions')
    for name in ('README.md', 'README.zh.md', 'docs/RIDGE-STREAM.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="ridge-stream"></a>', 1)[1].split('<a name="sparse-stream"></a>', 1)[0]
        require(all(k in body for k in (r'N^{p-1}/m^{p-2}', 'OMv', 'p+1', 'O_p(mz)',
                    r'mz/N^\epsilon', 'd=m')), f'{name} missing cost or conditional limits')
        if not name.startswith('README'):
            require(all(k in body for k in ('n^2s^{p-2}', 's^{p-1}', 'p-1', 'AGM',
                    'AC⁰', 'TC⁰', '2n', 'n^{2-')), f'{name} missing transfer parameters')
    for name in ('README.md', 'README.zh.md', 'docs/SPARSE-STREAM.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="sparse-stream"></a>', 1)[1].split('<a name="contact-filters"></a>', 1)[0]
        require(all(k in body for k in (r'(p\Delta)^2', 'L=0', 'Bitruss', 'OMv',
                r'N^{1/2-\epsilon}', 'K=3', r'K\ge4', r'u+q\ge1', r'u\ge1/2', r'q\ge1')),
                f'{name} missing history bound, freeze or online interface')
        if not name.startswith('README'):
            require(all(k in body for k in ('D=4n+10', 'p^{m-1}', '2n+4', '2n+2+h_j',
                    r'N^{1-\epsilon}', 'AC⁰', 'TC⁰')), f'{name} missing proof parameters')
    for name in ('README.md', 'README.zh.md', 'docs/CONTACT-FILTERS.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="contact-filters"></a>', 1)[1].split('<a name="facet-rows"></a>', 1)[0]
        require(all(k in body for k in (r'N^{1/2-\epsilon}', 'OMv', r'b\ge2', 'O_p(n)'))
                and ('至多接触一个原点' in body or 'at most one original point' in body),
                f'{name} missing contact restrictions or conditional bound')
        if not name.startswith('README'):
            require(all(k in body for k in (r'N^{1/p-\epsilon}', 'd=2p-w', 'Q=4C^2',
                    'D_F(2Q)', r'c\ge4', 'b+c=p', 'p/(p-1)')),
                    f'{name} missing size estimate or lossless qualification')
    for name in ('README.md', 'README.zh.md', 'docs/FACET-ROWS.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="facet-rows"></a>', 1)[1].split('<a name="tree-probes"></a>', 1)[0]
        require(all(k in body for k in (r'N^{1/p-\epsilon}', 'OMv', 'AC⁰', r'p\ge2')),
                f'{name} missing a model restriction or the conditional bound')
        if not name.startswith('README'):
            require(all(k in body for k in (r'\le B-1', r'D\ge B', 'U-V',
                    r'\Omega(\log N/\log\log N)', 'B=1,D=0')),
                    f'{name} missing the empty-name proof or biclique exception')
    for name in ('README.md', 'README.zh.md', 'docs/TREE-PROBES.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="tree-probes"></a>', 1)[1].split('<a name="mixed-ports"></a>', 1)[0]
        require(all(k in body for k in (r'\Theta_q(H^{1/q})', r'\Theta(\log\log N)',
                                         r'\Omega(\log N/\log\log N)', 'L+3')) and
                ('非自适应' in body or 'nonadaptive' in body) and
                ('未决' in body or 'open' in body),
                f'{name} inconsistent tree bounds or missing query restriction')
        if name.startswith('README'):
            require([r.split(']')[0] for r in body.splitlines() if r.startswith('| [')] ==
                    ['| [Core', '| [Truss', '| [Clique'], f'{name} missing a tree readout')
        else:
            require(r'h/2\le {u+q\choose q}' in body and 'D=t+1' in body, f'{name} missing proofs')
    for name in ('README.md', 'README.zh.md', 'docs/MIXED-PORTS.md', 'THEOREMS.md'):
        start, end = ('result', 'cover') if name.startswith('docs/') else ('mixed-ports', 'type-kernel')
        body = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
        section = body.split(f'<a name="{end}"></a>', 1)[0]
        rows = [s.split('|')[2].strip() for s in section.splitlines() if s.startswith('| ')][1:]
        require(len(rows) == 5 and [re.findall(r't<([wdg])_S', r) for r in rows] ==
                [[], ['w'], ['d'], ['g'], ['d']] and
                [i for i, r in enumerate(rows) if '源对' in r or 'source pairs' in r] == [1, 2],
                f'{name} inconsistent mixed quota tasks')
    for name in ('README.md', 'README.zh.md', 'docs/TYPE-KERNEL.md', 'THEOREMS.md'):
        start, end = ('result', 'trim') if name.startswith('docs/') else ('type-kernel', 'star-quotas')
        body = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
        section = body.split(f'<a name="{end}"></a>', 1)[0]
        rows = [s.split('|') for s in section.splitlines() if s.startswith('| ')][1:]
        require([[c.strip() for c in r[3:5]] for r in rows] ==
                [[g, '$M$'] for g in (r'$\min_r g_r$', '$D$', '$D$', '$M$')] and
                [re.findall(r'AC⁰|NL|L|P', r[2]) for r in rows] ==
                [['AC⁰'], ['L', 'P'], ['NL', 'P'], ['NL', 'P']],
                f'{name} inconsistent connected template table')
        if not name.startswith('README'):
            require(r'g_r=\max\left(A_r,\ \max_{b\in L_r}\lfloor k_{rb}/2\rfloor,\ '
                    r'\max_{b,c\in L_r,\ b\ne c}\min(k_{rb},k_{rc})\right)' in section,
                    f'{name} inconsistent root formula')
    for name in ('README.md', 'README.zh.md', 'docs/STAR-QUOTAS.md', 'THEOREMS.md'):
        start, end = ('result', 'projection') if name.startswith('docs/') else ('star-quotas', 'port-states')
        body = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
        section = body.split(f'<a name="{end}"></a>', 1)[0]
        rows = [s.split('|') for s in section.splitlines() if s.startswith('| ')][1:]
        require([[c.strip() for c in r[3:5]] for r in rows] == [
            ['$0$', '$A$'],
            [r'$\max(c,\lfloor B/2\rfloor)$', r'$\max(A,B)$'],
            [r'$\max(c,a_h-1,B-1)$', r'$\max(A,B)$'],
            [r'$\max(A,B-1)$', r'$\max(A,B)$']], f'{name} inconsistent incidence star cuts')
    for name in ('README.md', 'README.zh.md', 'docs/PORT-STATES.md', 'THEOREMS.md'):
        start, end = ('result', 'example') if name.startswith('docs/') else ('port-states', 'mutual')
        body = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
        section = body.split(f'<a name="{end}"></a>', 1)[0]
        rows = [s.split('|')[1].strip() for s in section.splitlines() if s.startswith('| ')]
        labels = [row.split('-')[0].split()[0] for row in rows if row.startswith(('P', 'N', 'L', 'AC⁰'))]
        require(labels == ['P', 'NL', 'L', 'AC⁰'], f'{name} inconsistent port state table')
    for name in ('README.md', 'README.zh.md', 'docs/MUTUAL.md', 'THEOREMS.md'):
        start, end = ('result', 'walk') if name.startswith('docs/') else ('mutual', 'quota-flow')
        body = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
        section = body.split(f'<a name="{end}"></a>', 1)[0]
        rows = [s.split('|') for s in section.splitlines() if s.startswith('| ')][1:]
        require([tuple(c.strip() for c in r[3:5]) for r in rows] ==
                [('0', '0'), ('0', '1')] + [('1', '1')]*3 and
                all(r[2].strip().startswith('['+cl) for r, cl in zip(rows,
                    ['AC⁰']*3 + ['NL', 'P'])), f'{name} inconsistent mutual support table')
    for name in ('README.md', 'README.zh.md', 'docs/QUOTA-FLOW.md', 'THEOREMS.md'):
        start, end = ('result', 'example') if name.startswith('docs/') else ('quota-flow', 'peer-layers')
        body = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
        section = body.split(f'<a name="{end}"></a>', 1)[0]
        rows = [s.split('|') for s in section.splitlines() if s.startswith('| ')][1:4]
        if name.startswith('README'):
            require([r[1].strip() for r in rows] == ['$g$', '$d$', '$m$'],
                    f'{name} inconsistent quota thresholds')
        else:
            require([[c.strip() for c in r[2:5]] for r in rows] ==
                    [['$d_2>0$', '$d_2=0<d$', '$d=0$'],
                     ['$t<g_2$', r'$g_2\le t<g$', r'$g\le t$'],
                     ['$t<d_2$', r'$d_2\le t<d$', r'$d\le t$']],
                    f'{name} inconsistent one-way trichotomies')
    for name in ('README.md', 'README.zh.md', 'docs/PEER-LAYERS.md', 'THEOREMS.md'):
        start, end = ('result', 'graph') if name.startswith('docs/') else ('peer-layers', 'total-quota')
        body = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
        section = body.split(f'<a name="{end}"></a>', 1)[0]
        rows = [s.split('|') for s in section.splitlines() if s.startswith('| ')][1:4]
        col = 2 if name.startswith('README') else 3
        require([row[1].strip() for row in rows] == ['$t<p$', r'$p\le t<q$', r'$q\le t$']
                and 'AC⁰' in rows[0][col] and rows[0][col].strip().startswith('P')
                and all('AC⁰' in row[col] for row in rows[1:])
                and all(r'$\Omega(\log N/\log\log N)$' in row[col+1] for row in rows[:2])
                and '$O(1)$' in rows[2][col+1], f'{name} inconsistent peer layers')
    for name in ('README.md', 'README.zh.md', 'docs/TOTAL-QUOTA.md', 'THEOREMS.md'):
        start, end = ('result', 'upper') if name.startswith('docs/') else ('total-quota', 'cover-family')
        section = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
        section = section.split(f'<a name="{end}"></a>', 1)[0]
        if name == 'THEOREMS.md':
            require(r'L_{\rm vertex}=T,\qquad L_{\rm event}=M+\max(0,T-K)' in section,
                    f'{name} incorrect total thresholds')
        else:
            rows = [s.split('|')[2].strip() for s in section.splitlines() if s.startswith('| ')][1:3]
            require(rows == ['$T$', r'$M+\max(0,T-K)$'], f'{name} incorrect total thresholds')
        require('$T>M$' in section and 'AC⁰' in section, f'{name} missing total quota regime')
    for stem, stop, other in [('ROLE-PRODUCT', 'graph', 'event-index'),
                              ('COVER-FAMILY', 'matching', 'role-product')]:
        for name in ('README.md', 'README.zh.md', f'docs/{stem}.md', 'THEOREMS.md'):
            start, end = ('result', stop) if name.startswith('docs/') else (stem.lower(), other)
            body = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
            rows = [row.split('|') for row in body.split(f'<a name="{end}"></a>', 1)[0].splitlines()
                    if row.startswith('| ')][1:]
            first = 2 if name.startswith('README') else 3
            classes = [[v.strip().split()[0].split('-')[0] for v in row[first:first+2]] for row in rows]
            require(classes == [['AC⁰', 'AC⁰'], ['AC⁰', 'P'], ['P', 'P']],
                    f'{name} inconsistent {stem} classification')
            if first == 3:
                require(all(row[2].strip().split()[0] == 'P' for row in rows),
                        f'{name} inconsistent static or raw {stem} bounds')
    for name in ('README.md', 'README.zh.md', 'docs/EVENT-INDEX.md', 'THEOREMS.md'):
        body = (ROOT/name).read_text()
        if not name.startswith('docs/'):
            body = body.split('<a name="event-index"></a>', 1)[1].split('<a name="event-product"></a>', 1)[0]
        rows = [row for row in body.splitlines() if row.startswith('| ')][1:]
        bounds = [[v.strip() for v in row.split('|')[1:4]] for row in rows]
        low = [['$B<q$', '0', '0'], ['$B=q$', '0', '$B$']]
        mid = ([r'$q<B\le2q$'] if name == 'THEOREMS.md' else ['$q<B<2q$', '$B=2q$'])
        require(bounds == low + [[b, '$B-1$', '$B$'] for b in mid] + [['$B>2q$', '$B$', '$B$']],
                f'{name} inconsistent multiplicity theorem')
    # The exceptional low layer has four independent single-step readouts.
    for name, start, end in [('THEOREMS.md', 'tag-channels', 'role-cone'),
                             ('docs/TAG-CHANNELS.md', 'result', 'copy')]:
        body = (ROOT/name).read_text().split(f'<a name="{start}"></a>', 1)[1]
        body = body.split(f'<a name="{end}"></a>', 1)[0]
        table = [row.split('|')[2:6] for row in body.splitlines()
                 if row.startswith('| ') and row.count('|') == 6][1:]
        classes = [[item.strip().split()[0] for item in row] for row in table]
        require(classes == [['P']*4, ['AC⁰', 'AC⁰', 'P', 'P'],
                            ['NL', 'P', 'P', 'P'], ['AC⁰', 'AC⁰', 'NL', 'NL']],
                f'{name} inconsistent two-tag single-step cases')
    for name,first,last in [('docs/LINK-INDEX.md', 'result', 'link'),
                            ('README.md', 'links', 'stream'), ('README.zh.md', 'links', 'stream')]:
        body = (ROOT/name).read_text()
        section = body.split(f'<a name="{first}"></a>',1)[1].split(f'<a name="{last}"></a>',1)[0]
        thresholds = [line.split('|')[2].strip() for line in section.splitlines() if line.startswith('| ')][1:]
        require(thresholds == ['1', '2', '2', '2', r'$\infty$'], f'{name} invalid birth-index thresholds')
    for name, start, end in [('docs/FROZEN-RANK.md', 'result', 'trace'),
                             ('README.md', 'rank-transfer', 'channels'),
                             ('README.zh.md', 'rank-transfer', 'channels'),
                             ('docs/PATH-PEEL.md', 'result', 'tree'),
                             ('README.md', 'path', 'order'), ('README.zh.md', 'path', 'order'),
                             ('docs/FROZEN-FLAG.md', 'result', 'trace'),
                             ('docs/FROZEN-ORDER.md', 'result', 'cut'),
                             ('README.md', 'order', 'links'), ('README.zh.md', 'order', 'links')]:
        body = (ROOT/name).read_text()
        section = body.split(f'<a name="{start}"></a>', 1)[1].split(f'<a name="{end}"></a>', 1)[0]
        rows = [line for line in section.splitlines() if line.startswith('| ')][1:]
        counts = [[c.strip(' *') for c in row.split('|')[2:4]] for row in rows]
        expected = [['2', '2'], ['1', '2']]
        if end in ('cut', 'links'):
            expected.append(['1', '2'])
        require(counts == expected, f'{name}#{start} invalid frozen birth thresholds')
    for name, start, end in [('docs/CORE-CHANNELS.md', 'result', 'one'),
                             ('README.md', 'channels', 'oracle'), ('README.zh.md', 'channels', 'oracle')]:
        body = (ROOT/name).read_text()
        section = body.split(f'<a name="{start}"></a>', 1)[1].split(f'<a name="{end}"></a>', 1)[0]
        rows = [line for line in section.splitlines() if line.startswith('| ')][1:]
        require(len(rows) == 7, f'{name} needs seven Core threshold rows')
        for i, (row, proof) in enumerate(zip(rows, ('scalar', 'typed', 'ports', 'typed', 'time', 'typed', 'ports'))):
            flag = '$B-1$' if i in (0, 2, 4, 6) else '$B$'
            require([x.strip() for x in row.split('|')[2:4]] == [flag, '$B$'] and
                    f'#{proof})' in row, f'{name} invalid Core thresholds or proof in {row}')
    online = stream_bounds(ROOT / 'docs/TWIN-STREAM.md')
    require(len(online) == 5 and all(stream_bounds(ROOT / name) == online
            for name in ('README.md', 'README.zh.md')), 'Online thresholds differ from the proof')
    bounds = query_bounds(ROOT / 'docs/PINS.md')
    require(len(bounds) == 5 and all(query_bounds(ROOT / name) == bounds
            for name in ('README.md', 'README.zh.md')), 'Old-table thresholds differ from the proof')
    en, zh = [entries[ROOT/name] for name in ('README.md', 'README.zh.md')]
    require(en[1] == zh[1], 'Proof targets differ between English and Chinese matrices')
    require(set(en[0]) - {'README.zh.md'} == set(zh[0]) - {'README.md'},
            'Navigation differs between English and Chinese homepages')
    print(f'PASS. {len(entries)} documents, {sum(len(x[0]) for x in entries.values())} '
          'link occurrences, 63 complexity cells per language, matching proof links, prior-work navigation, matching updates, mixed-batch overlap, transversal exponents, edit degree, window rates, interval peeling, Bitruss worst-case thresholds, independent probes, adaptive depth, core forests, shared inputs, bounded rounds, exact recovery, layer selection, multipartite counts, directed quotas, overlap capacity, single-record representations, total edge budgets, two full tables, shared edits, maximal loss threshold, joint rank boundary, rank five readouts, global promotion gap, rank switch, joint peeling, batched updates, induced counting, vertex activation, extension counts, third birth conditions, online prefix bounds, bounded edit histories, intersection shapes, local participation, tree probes, mixed quotas, connected type graphs, incidence stars, port states, mutual support, one-way quotas, parallel and online thresholds, total thresholds, overlapping and exclusive quotas, multiplicity thresholds, event triples, fixed histories, frozen graph, receiver, type, tag and role tables, seven Core thresholds, both five-model tables and the maximal-face thresholds.')


if __name__ == '__main__':
    main()
