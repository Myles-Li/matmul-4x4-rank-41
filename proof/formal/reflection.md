# A common normal from the reflected formula

The formal argument returns to the orientation obtained by transposing the first input and interchanging the second input and the output test in the trace identity. We explain the step from the [nine-dimensional alternative](system.md) to a two-dimensional system on a **fixed** hyperplane. The argument needs simultaneous choices in the two orientations.

## Three independent functionals

Use $x y,p y$ as the two radial matrices in the first orientation. Write $y x^t,q' x^t$ for their radial counterparts in the reflected orientation, with covectors and vectors transposed as necessary. Thus $x q'$ lies in the original first slot $L$, and $q'$ is independent of $y$.

Let $U_y$ be the four-space of paired inputs, with normalized contractions $A_c$, so that $A_y=0$ and $A_{b_0}=1$. Write $s(u)$ for the coefficient representing $u$ in this normalization and $\psi(u)$ for its correction at $b_0$. The correction at $c$ is $\psi(A_cu)$. The image of $\psi$ is a line. Thus


$$
U'=\ker(\psi A_{q'})\qquad\text{has dimension at least three.}
$$


For $u\in U'$ form $w=F(x,s(u))$. Its outputs on the first matrices $xy,xq',py$ have the form $x\otimes h,x\otimes k,x\otimes l$, respectively, by the vanishing corrections. These are statements about actual words.

Let $\Sigma'$ be the kernel of the reflected output on active words. Its annihilator consists of the original physical words $V(B)$ on those labels. If $w=V(B)$ there, the first and third evaluations give $x\otimes h=x\otimes yB$ and $x\otimes l=p\otimes yB$. Independence forces $h=l=0$. These are the two radial rows of $s(u)$, which determine $u$. So $u\mapsto w|_{\Sigma'}$ is injective.

The reflected quotient $Q'$ is $\Sigma'$ modulo the two spaces of radial words generated at $y x^t,q'x^t$ by matrices with $x^t C=0$. The first two evaluations annihilate these spaces by the trace pairing. The third annihilates the shared variation in direction $p$, represented by the first read at $(p y)^t$ on matrices with $x^tC=p^tC=0$. Consequently, writing $s'$ for the rank of this shared variation and $c'=\dim Q'=f'-2$, we have


$$
s'+3\le c',\qquad f'\ge5.
$$


The implementations are `NineReflected`, `NineVisible`, `NineWindow` and `NineGap`.

## Counting the paired inputs

Let $g'$ denote the dimension of the reflected returning-test quotient $G'$, and $k'$ the rank of its variation map $Q'\to G'$ in direction $p$. Write $m=\dim\ker A_{q'}$. Two earlier linear estimates give


$$
g'\le s'+2(c'-k'),\qquad g'-k'\le m.
$$


For the first, the shared variation and two transverse first variations on the common kernel supply the returning quotient. On the kernel of the shared variation both transverse maps land in the kernel of the variation $Q'\to G'$, by commutation. For the second, dualize the cokernel of the latter map. Each dual vector supplies a joint test, hence a paired input in the original orientation killed by contraction at $q'$. The joint-test map is injective. These are `twin_size`, `shared_rank` and `Mirror.joint`. Combining the three estimates gives


$$
3g'+3\le3c'+2m.
$$


The numerical inequalities for the reflected orientation with $n'\le15$, $f'\ge5$, and $f'\le e'$ when $n'=12$, imply $g'\ge c'$ except possibly at


$$
(n',e',r',f',g')=(14,5,4,8,5).
$$


This finite implication is `Nine.budget`. We treat its exception below. It follows that $m\ge2$.

For the reverse bound, the scalar correction on the four-space of coefficients $s(U_y)$ maps onto $\ker y$. Indeed its kernel is one-dimensional and its values are killed by $y$. Thus $q'$ gives a nonzero contraction on this image and $\dim U'=3$. Complete $y,q'$ by covectors $d,e$. Both $A_d,A_e$ take $\ker A_{q'}$ into $U'$, since the correction interchanges the two contractions. Every nontrivial linear combination is injective there. A further vanishing contraction would put both matrices of a nonzero pair on one line. If $m\ge3$, an injective map to $U'$ first forces equality of dimensions, then the binary pencil has a singular member over $\mathbb C$. Hence $m=2$.

## Why the normal can be fixed

All the selection conditions needed for the earlier exclusions were imposed on both orientations. If the transposed first pencil also had full combined column support, we could apply the same reduction with the orientations reversed. The visibility condition needed for that reversal is supplied by the finite subspace exclusions in `NineChoice`. The reflected pair space would have dimension four, contrary to $f'\ge5$. There is therefore a nonzero $q$, depending only on the two original first reads, such that $a q\in L$ for every $a\in O$. These covectors belong to $\langle y,q'\rangle$, since the two conditions on the first-slot matrices $x q$ have independent coefficients. The vector $y$ does not itself have the stated property. Thus $q$ is independent of $y$ and $\ker A_q=\ker A_{q'}$. This is the fixed choice used in the [six-dimensional section](section.md).

## The exceptional reflected tuple

In this paragraph all spaces and letters refer to the reflected orientation and we drop primes. We give the spectral argument in `NinePartial` through `NineSpectrum`. Let $E$ be the space of paired rows, $W=\{w:(0,w)\in E\}$. Its first projection is full, so $\dim W=1$. The space $\mathcal J$ of decoded changes on the output kernel has dimension eight. Its projection to the two transverse rows has dimension three. The kernel of that projection contains the five-space of matrices $p\otimes u-x\otimes v$ for $(u,v)\in E$, and so equals it. Since $p\otimes W$ lies in the kernel, we have $(w,0)\in E$ for every $w\in W$.

Choose a linear section of $E$ over its first row and transpose its second component to obtain $K$. For $z\in W^\perp$ we have $v z=u Kz$ for every $(u,v)\in E$, independently of this choice. Hence $W^\perp$ is a $K$-invariant three-space. Each eigenspace there has dimension at most one. Indeed its vectors annihilate every row $v-cu$ for the eigenvalue $c$. Such rows span at least three dimensions since the eight-dimensional pair space injects by the difference of its two matrices into matrices with columns in a three-space.

For each active label $i$, let $r_i=a_i(py)/a_i(xy)$ and let $W_i$ be its output. The equation for a lifted coordinate of the label space gives a single $M_i\in\mathcal J$ such that


$$
M_i z=r_i W_i z-W_i Kz\qquad(z\in W^\perp).
$$


This follows by decomposing the two decoded outputs into paired rows and an error in $\mathcal J$. The paired-row contributions cancel on $W^\perp$.

There is no chain $Kz=cz,\ Kv=cv+z,\ z\ne0$ in this space. The map $M\mapsto(Mz,Mv)$ on $\mathcal J$ has rank at most three. On the five-space above it depends only on $uz,uv$. Of the remaining three dimensions, two can be represented by transverse columns tensored with $W$, invisible to both tests. But if $r_i\ne c$, then $W_i z$ lies in the first projection of this image. For $r_i=c$, $M_i z=0$ and $M_i v=-W_i z$. Thus all $W_i z$ belong to the sum of that first projection and the second projection on its kernel. These vectors span four dimensions by correctness on the active first slot. This contradicts the rank bound.

Finally take an eigenvector $z\ne0$ of eigenvalue $c$. Every label active at $(p-cx)y$ has $W_i z\in\mathcal J z$ by the same equation. The regular radial variation at $y$ puts the pairs


$$
\bigl(A((p-cx)b),N((p-cx)b)\bigr),\qquad b\in K^*_{\rm inner},
$$


in the two transverse readings of $\mathcal J z$, where $A,N$ are the two first reads. This image has dimension at most one, since the transverse projection of $\mathcal J$ has dimension three and contains the two copies of $W$. Choose two $b$'s dual to $A(x\,\cdot),N(x\,\cdot)$. The resulting determinant is $\det(M-cI_2)$ for a fixed two-by-two matrix $M$. Every eigenvalue is therefore a root of a monic quadratic. On the other hand the invariant three-space needs three distinct eigenvalues, since each eigenspace has dimension at most one and there are no nontrivial chains. This excludes the tuple.
