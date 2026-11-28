"""Exact rank test for removing memory overlap in the weak-Davies bound."""
from itertools import combinations,product
def perm(wires,i):
    bits = [(i >> (3-j)) & 1 for j in range(4)]
    return sum(bits[w] << (3-j) for j,w in enumerate(wires))
def kronecker(i,j):return int(i==j)
def Bright(i,j):
    # 8(I-P_K), K is spin 1 inside triplet x triplet.
    ops=[(0,1,2,3),(1,0,2,3),(0,1,3,2),(1,0,3,2)]
    return 8*kronecker(i,j)-sum(kronecker(perm(w,i),j)-kronecker(perm(w,i),perm((2,3,0,1),j)) for w in ops)
H=[[Bright(i,j) for j in range(16)] for i in range(16)]
assert all(sum(H[i][k]*H[k][j] for k in range(16))==8*H[i][j] for i,j in product(range(16),repeat=2))
def lin(i,j,u,v):return sum(H[2*i+a][u]*H[2*j+a][v]-H[2*i+a][v]*H[2*j+a][u] for a in (0,1))
prime=1009
matrix=[[lin(i,j,u,v)%prime for u,v in combinations(range(16),2)] for i,j in combinations(range(8),2)]
pivot=0
for col in range(len(matrix[0])):
    if pivot==28:break
    rows=[i for i in range(pivot,len(matrix)) if matrix[i][col]]
    if not rows:continue
    ii=rows[0];matrix[ii],matrix[pivot]=matrix[pivot],matrix[ii]
    a=matrix[pivot]; norm=pow(a[col],prime-2,prime)
    for i in range(pivot+1,len(matrix)):
        mult=matrix[i][col]*norm%prime
        matrix[i]=[(y-mult*x)%prime for x,y in zip(a,matrix[i])]
    pivot+=1
assert pivot==28
print("Exact surjectivity: rank 28 modulo 1009 for the bright-sector skew map.")
