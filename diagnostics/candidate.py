#!/usr/bin/env python3
"""Raw14, single-zero, left-first, unit-decrement candidate.

This file is an exact-step simulator and candidate table, not a proof.
State O has the only halting cell. A is the blank-tape initial state.
"""
from pathlib import Path
import argparse
import json
import math

NAMES = 'ABCDEFGHIJKLMNOPQRSU'
TEXT = '''1LJ 0RF
0RJ 1LU
1RP 1LC
0LE 1RG
1LQ 1LE
1LQ 1RF
0RH 0LB
0LM 1RO
1RB 0LI
1RJ 0RK
1RL 1RK
0LM 0LS
1LN 1LM
1LE 0LC
--- 1RD
1RO 1RP
0RA 0LR
0RH 1LR
1LI 1LS
0RB 0LU'''
TABLE = {s+str(b): a for s,row in zip(NAMES,TEXT.splitlines())
         for b,a in enumerate(row.split())}

def blocks(ones):
    bs=[]
    for x in sorted(ones):
        if bs and bs[-1][1]+1 == x: bs[-1][1]=x
        else: bs.append([x,x])
    return bs

def decode(ones,h,s):
    if s != 'H': return None
    bs=blocks(ones)
    if len(bs)!=2 or bs[1][0]-bs[0][1]!=2: return None
    if h not in (bs[0][0],bs[1][0]): return None
    return dict(p=bs[0][1]-bs[0][0],q=bs[1][1]-bs[1][0],
                right=h==bs[1][0],origin=bs[0][0])

def initial(p,q,right=False):
    return set(range(p+1)) | set(range(p+2,p+q+3)), p+2 if right else 0, 'H'

def prime(n): return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))

def run(ones,h,s,cap=1000000,stop_entry=True,trace=False):
    ones=set(ones); hist=[]; entries=[]; seen={}
    for k in range(cap+1):
        if trace: hist.append(dict(step=k,state=s,head=h,blocks=blocks(ones)))
        if (d:=decode(ones,h,s)):
            entries.append(dict(step=k,**d))
            if k and stop_entry:
                return dict(reason='entry',steps=k,**d,blocks=blocks(ones),entries=entries,trace=hist)
        key=(s,h,frozenset(ones))
        if key in seen:
            return dict(reason='cycle',steps=k,cycle_start=seen[key],state=s,head=h,
                        blocks=blocks(ones),entries=entries,trace=hist)
        seen[key]=k
        cell=s+str(int(h in ones)); a=TABLE[cell]
        if a == '---':
            return dict(reason='halt',cell=cell,steps=k,state=s,head=h,
                        blocks=blocks(ones),entries=entries,trace=hist)
        if k == cap:
            return dict(reason='step_limit',steps=k,state=s,head=h,
                        blocks=blocks(ones),entries=entries,trace=hist)
        if a[0]=='1':ones.add(h)
        else:ones.discard(h)
        h += 1 if a[1]=='R' else -1
        s=a[2]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',required=True)
    a=ap.parse_args()
    cases=[]
    for p,q,right in [(9,3,False),(5,9,True),(3,3,True),(5,7,True),
                      (1,9,False),(0,10,False),(8,0,False),(7,1,True),(3,3,False)]:
        r=run(*initial(p,q,right));r.update(input_p=p,input_q=q,input_right=right)
        cases.append(r)
    boot=run(set(),0,'A',trace=True)
    Path(a.output).write_text(json.dumps(dict(scope='Finite exact-step diagnostics',
        machine=TEXT,cases=cases,boot=boot),indent=2)+'\n')
    for r in cases:
        print({k:v for k,v in r.items() if k not in ('trace','entries')})
    print('BOOT',{k:v for k,v in boot.items() if k not in ('trace','entries')})

if __name__=='__main__':main()
