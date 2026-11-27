"""Attribute the 8,191 mergers in the fixed window to their incoming edges."""
from collections import Counter
from square_window import divisor_data
from synchronizing_square import START, SQUARE, WIDTH

z = SQUARE+1265
tau, _ = divisor_data(START, z-1)
incoming = [[] for _ in range(z-START+1)]
events, losses, edges = Counter(), Counter(), Counter()
live = WIDTH
landmarks = []
for i, sources in enumerate(incoming):
    groups = len(sources) + int(i < WIDTH)
    if not groups:
        continue
    if groups > 1:
        events[groups] += 1
        lost = groups-1
        losses[max(sources)] += lost
        live -= lost
        while len(landmarks) < 6 and live <= [4096,1024,128,16,2,1][len(landmarks)]:
            landmarks.append((START+i-SQUARE,live))
    if START+i != z:
        jump = tau[i]
        incoming[i+jump].append(jump)
        edges[jump] += 1
assert live == 1 and sum(losses.values()) == WIDTH-1
print('distinct visited edges:',sum(edges.values()),'largest step:',max(edges))
print('merge nodes by number of incoming groups (including a new seed):',dict(sorted(events.items())))
print('net mergers classified by largest incoming jump, cumulative:')
for cap in (16,32,64,128,256,512,1024,2048,4096):
    print(cap,sum(v for d,v in losses.items() if d <= cap))
print('square offset and number of lineages still distinct, including all future seeds:',landmarks)
