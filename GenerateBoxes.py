from CheckLift import *
from leaf import rat,leaf
from pathlib import Path
import sys, re
ws=Path(__file__).resolve().parent
P=[(zero,one),(zero,rmax)]
N=[(zero,F(16,25)),(zero,rmax),(zero,F(3))]
def grow(box,t):
    if upper(box)<0:
        i=len(t)
        t.append(box)
        return i
    _,j=max(((b-a)/(5 if i==2 else 1),i) for i,(a,b) in enumerate(box))
    a,b=box[j]
    v=(a+b)/2
    A=grow(box[:j]+[(a,v)]+box[j+1:],t)
    B=grow(box[:j]+[(v,b)]+box[j+1:],t)
    return j,A,B,box
def args(b):return " ".join(rat(v) for pair in b for v in pair)
def valid(b,phi='Z8I.phiCheck'):
    tag='pos' if len(b)==2 else 'neg'
    return tag+'OK '+phi+' '+args(b)+' '+leaf(b)+' = true'
p,n=[],[]
pt,nt=grow(P,p),grow(N,n)
assert len(p)==259 and len(n)==1124
opt="""namespace Planar.Z8K
open Z8J
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
"""
chunk=96
def splitrows():
    for s,L in [('P',p),('N',n)]:
        for j in range(0,len(L),chunk):
            name='Z8K'+s+str(j//chunk).zfill(2)
            h='import Z8JData\nimport Z8IBool\n'+opt
            for i,b in enumerate(L[j:j+chunk],j):
                h+='theorem '+s+str(i)+' : '+valid(b)+' := by decide +kernel\n'
            yield name,h+'end Planar.Z8K\n'
if __name__=='__main__' and sys.argv[1]=='write':
    for name,h in splitrows():
        (ws/(name+'.lean')).write_text(h,'utf8',newline='\r\n')

def realargs(box):
    return ' '.join('(↑'+rat(a)+' : ℝ)' for pair in box for a in pair)
def combine(tag,tree):
    pol=tag[5]
    out=[]
    def rec(t,root=False):
        if type(t) is int:
            return f'({tag}.leaf ({tag[5:].lower()}_sound (phi := Z8I.phiCheck) Z8I.phiCheck_sound {pol}{t}))',1
        j,a,b,box=t
        x,r=rec(a)
        y,s=rec(b)
        v='('+tag+'.split'+'PKU'[j]+' '+x+'\n    '+y+')'
        if r+s>21 or root:
            name='tree'+tag+('Root' if root else str(len(out)))
            out.append('theorem '+name+' : '+tag+' '+realargs(box)+' :=\n  '+v+'\n')
            return name,1
        return v,r+s
    rec(tree,True)
    return '\n'.join(out)
if __name__=='__main__' and sys.argv[1]=='join':
    imports='import Z8GTrees\nimport Z8JSound\nimport Z8IPhi\n'
    for s,t,l in [('P',pt,'Pos'),('N',nt,'Neg')]:
        h=imports+''.join('import '+name+'\n' for name,_ in splitrows() if name[3]==s)
        h+=opt+'open Z8G\n\n'+combine('Cover'+l,t)
        (ws/('Z8KTree'+l+'.lean')).write_text(h+'end Planar.Z8K\n','utf8',newline='\r\n')
