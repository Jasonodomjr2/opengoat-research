"""Check the published 640-vertex coloring using only the Python standard library.

Usage: python3 Verify_Three_Color_640.py Three_Color_640_Coloring.json
"""
import argparse
import hashlib
import json
import math
import random
from pathlib import Path

def original_graph():
    n=640
    key='OpenGoat three-color difficulty series v1 | midrange | 1 | 640 | 4.7'
    rng=random.Random(int.from_bytes(hashlib.sha256(key.encode()).digest()[:8],'big'))
    step=math.log1p(-4.7/(n-1))
    rows=[0]*n
    edges=[]
    for v in range(1,n):
        u=int(math.log1p(-rng.random())/step)
        while u<v:
            edges.append((u,v))
            rows[v]|=1<<u
            rows[u]|=1<<v
            u+=1+int(math.log1p(-rng.random())/step)
    h=hashlib.sha256(n.to_bytes(4,'little'))
    for row in rows:
        h.update(row.to_bytes((n+7)//8,'little'))
    return edges,h.hexdigest()

def main(path):
    data=json.loads(path.read_text())
    edges,digest=original_graph()
    if digest!='039724260e6d4702305dd106b0352f6ed0efbcb4d95912b2e7d5d3c069d38c9b' or data.get('sha256')!=digest:
        raise SystemExit('Graph fingerprint mismatch')
    colors=data['colors']
    if len(colors)!=640 or any(type(c) is not int or c not in (0,1,2) for c in colors):
        raise SystemExit('Expected exactly 640 colors from {0,1,2}')
    for u,v in edges:
        if colors[u]==colors[v]:
            raise SystemExit(f'Edge {u},{v} has the same color at both ends')
    print(f'Valid three-coloring: {len(colors)} vertices and {len(edges)} checked edges.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('coloring',type=Path)
    main(p.parse_args().coloring)
