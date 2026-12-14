From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelQuery Require Import Physical World Syntax.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).

Definition read {n} G (v:nat->term n) i k p t
 (all:derives G(fm v(within i(V k)p))) (le:derives G(less_equal t(set v i t k))) :
 derives G(fm(set v i t)p).
Proof. pose proof(all_read G v i (Arr(Le(V i)(V k))p)t all)as f.
 cbn [fm tm] in f;unfold set at 1 in f;rewrite Nat.eqb_refl in f;exact(mp f le). Qed.
Lemma move_at {w j} (f:move w j) (v:nat->term(dim w))(u:nat->term(dim j)) A
 (frame:forall i,trename(ren f)(v i)=u i)(d:proves w(fm v A)):proves j(fm u A).
Proof. pose proof(transport f _ d) as h;now rewrite (Cut.template_ren A _ v u frame) in h. Qed.
Ltac regs := let idx:=fresh "idx" in intro idx;unfold set;
 repeat match goal with |- context [Nat.eqb idx ?k] => destruct(Nat.eqb idx k) end;
 try rewrite ?fields,?rename_numeral;reflexivity.
Definition basis_of w (c:proves w(literal w certificate)) : proves w(literal w basis) := rhs(rhs c).
Definition atomic_of w a (c:proves w(literal w certificate)):proves w(literal w(atomic a)).
Proof. pose(h:=rhs(basis_of w c));destruct a;[exact(lhs h)|exact(lhs(rhs h))|exact(rhs(rhs h))]. Qed.

Definition aenv w i j r := set(set(set(bank w)17 i)18 j)21 r.
Definition arow w a i j r := fm(aenv w i j r)(matching a 17 18 21).
Lemma atom_choose w a i j Z (c:proves w(literal w certificate))
 (bi:proves w(cap w 12 i))(bj:proves w(cap w 12 j))
 (use:forall v(f:move w v)r,proves v(cap v 2 r)->
   proves v(arow v a(trename(ren f)i)(trename(ren f)j)r)->proves v(frename(ren f)Z)):
 proves w Z.
Proof.
 pose(mid:=witness 21(V 2)(matching a 17 18 21)).
 pose proof(read _ (bank w) 17 12 (within 18(V 12)mid) i (atomic_of w a c) bi)as h.
 pose proof(read _ _ 18 12 mid j h bj)as ex.
 eapply (ex_open w _ 21 (Both (Algebra.small 21)(matching a 17 18 21)) Z);[exact ex|]. intros v f r data;apply(use v f r).
 - unfold cap;rewrite <-(fields f 2);exact(lhs data).
 - pose proof(rhs data)as ok;unfold arow,aenv;erewrite fm_ext;[exact ok|regs].
Qed.
Definition at_atom w a i j r e x y (row:proves w(arow w a i j r))
 (ee:proves w(cap w 1 e))(xx:proves w(cap w 0 x))(yy:proves w(cap w 0 y))
 (dx:proves w(dig w e i x))(dy:proves w(dig w e j y)):
 proves w(iff (inc w r e) (pred (bank w) a x y)).
Proof.
 pose(body:=Arr (digit(V 22)(V 17)(V 26))(Arr(digit(V 22)(V 18)(V 27))(Algebra.equivalent(Algebra.incidence 21 22)(edge a (V 26)(V 27))))).
 pose proof(read _ _ 22 1 (within 26(V 0)(within 27(V 0)body)) e row ee)as h.
 pose proof(read _ _ 26 0 (within 27(V 0)body) x h xx)as h2.
 pose proof(read _ _ 27 0 body y h2 yy)as h3. destruct a;exact(mp(mp h3 dx)dy).
Qed.

Definition unary (negate:bool):=if negate then Algebra.negative else Algebra.quantified.
Definition uenv w a r := set(set(bank w)20 a)21 r.
Definition urow w neg a r:=fm(uenv w a r)(unary neg 20 21).
Lemma unary_choose w neg a Z (c:proves w(literal w certificate))(ba:proves w(cap w 2 a))
 (use:forall v(f:move w v)r,proves v(cap v 2 r)->
   proves v(urow v neg(trename(ren f)a)r)->proves v(frename(ren f)Z)):proves w Z.
Proof.
 assert(all:proves w(literal w(Algebra.closure(unary neg)))) by
   (destruct neg;[exact(lhs(lhs c))|exact(rhs(lhs c))]).
 pose proof(read _ _ 20 2 (witness 21(V 2)(unary neg 20 21)) a all ba)as ex. eapply (ex_open w _ 21 (Both(Algebra.small 21)(unary neg 20 21)) Z);[exact ex|].
 intros v f r data;apply(use v f r);[unfold cap;rewrite <-(fields f 2);exact(lhs data)|].
 pose proof(rhs data)as ok;unfold urow,uenv;erewrite fm_ext;[exact ok|regs].
Qed.
Definition box w a e := fm(set(uenv w a zero)22 e)(Algebra.box 22(Algebra.incidence 20 24)).
Lemma negative_at w a r e (row:proves w(urow w true a r))(ee:proves w(cap w 1 e)):
 proves w(iff (inc w r e)(neg(inc w a e))).
Proof. exact(read _ _ 22 1 (Algebra.equivalent(Algebra.incidence 21 22)(Not(Algebra.incidence 20 22))) e row ee). Qed.
Lemma box_at w a r e (row:proves w(urow w false a r))(ee:proves w(cap w 1 e)):
 proves w(iff (inc w r e)(box w a e)).
Proof. exact(read _ _ 22 1 (Algebra.equivalent(Algebra.incidence 21 22)(Algebra.box 22(Algebra.incidence 20 24))) e row ee). Qed.

Definition benv w a b r := set(set(set(bank w)20 a)19 b)21 r.
Definition brow w a b r:=fm(benv w a b r)(arrow 20 19 21).
Lemma binary_choose w a b Z (c:proves w(literal w certificate))
 (ba:proves w(cap w 2 a))(bb:proves w(cap w 2 b))
 (use:forall v(f:move w v)r,proves v(cap v 2 r)->
   proves v(brow v(trename(ren f)a)(trename(ren f)b)r)->proves v(frename(ren f)Z)):proves w Z.
Proof.
 pose(mid:=witness 21(V 2)(arrow 20 19 21)).
 pose proof(read _ _ 20 2 (within 19(V 2)mid) a (lhs(rhs c)) ba)as h.
 pose proof(read _ _ 19 2 mid b h bb)as ex. eapply(ex_open w _ 21 (Both(Algebra.small 21)(arrow 20 19 21)) Z);[exact ex|].
 intros v f r data;apply(use v f r);[unfold cap;rewrite <-(fields f 2);exact(lhs data)|].
 pose proof(rhs data)as ok;unfold brow,benv;erewrite fm_ext;[exact ok|regs].
Qed.
Lemma arrow_at w a b r e (row:proves w(brow w a b r))(ee:proves w(cap w 1 e)):
 proves w(iff (inc w r e)(implication(inc w a e)(inc w b e))).
Proof. exact(read _ _ 22 1 (Algebra.equivalent(Algebra.incidence 21 22)(Arr(Algebra.incidence 20 22)(Algebra.incidence 19 22))) e row ee). Qed.
Lemma a_move {w v}(f:move w v)a i j r:proves w(arow w a i j r)->
 proves v(arow v a(trename(ren f)i)(trename(ren f)j)(trename(ren f)r)).
Proof. apply(move_at f);unfold aenv;regs. Qed.
Lemma u_move {w v}(f:move w v)n a r:proves w(urow w n a r)->
 proves v(urow v n(trename(ren f)a)(trename(ren f)r)).
Proof. apply(move_at f);unfold uenv;regs. Qed.
Lemma b_move {w v}(f:move w v)a b r:proves w(brow w a b r)->
 proves v(brow v(trename(ren f)a)(trename(ren f)b)(trename(ren f)r)).
Proof. apply(move_at f);unfold benv;regs. Qed.
