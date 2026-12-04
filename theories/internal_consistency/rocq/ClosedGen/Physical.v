(** Assignment cons is the successor of the square pairing used by ClosedCut. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual.
From ModelQuery Require Import World.
From UniformTarget Require Partial.
From ClosedCut Require Laws Stabilizer.
Import FirstOrder FunctionalSyntax ListNotations.
Definition cons {n} (x s:term n):=successor(addition(multiplication(addition x s)(addition x s))x).
Definition row {n}(x s c:term n):=equal(cons x s)c.
Fixpoint pack {n}(xs:list(term n)):=match xs with []=>zero|x::ys=>cons x(pack ys) end.
Definition rho {n}(xs:list(term n))i:=nth i xs zero.
Definition liftv {n}(xs:list(term n)):=map(trename fsucc)xs.
Definition mv {w j}(f:move w j):=trename(ren f).
Definition moved {w j}(f:move w j)(xs:list(term(dim w))):=map(mv f)xs.
Lemma pack_map {n m}(g:term n->term m) xs
 (z:g zero=zero)(pair:forall a b,g(cons a b)=cons(g a)(g b)):g(pack xs)=pack(map g xs).
Proof. induction xs;cbn [pack map];[exact z|now rewrite pair,IHxs]. Qed.
Lemma pack_ren {n m}(r:Fin n->Fin m) xs:trename r(pack xs)=pack(map(trename r)xs).
Proof. apply pack_map;reflexivity. Qed.
Lemma pack_sub {n m}(r:Fin n->term m) xs:tsubst r(pack xs)=pack(map(tsubst r)xs).
Proof. apply pack_map;reflexivity. Qed.
Lemma rho_map {n m}(f:term n->term m) xs i (z:f zero=zero):f(rho xs i)=rho(map f xs)i.
Proof. unfold rho;revert i;induction xs;intros [|i];cbn;auto. Qed.
Definition admitted P w xs:=forall x,In x xs->proves w(Virtual.test P x).
Lemma fits_move P {w j}(f:move w j) xs:admitted P w xs->admitted P j(moved f xs).
Proof. intros h a ha;apply in_map_iff in ha as[x[<- hx]];unfold mv;rewrite <-Virtual.test_ren;apply transport,h,hx. Qed.
Lemma moves_list {w j k}(f:move w j)(g:move j k) xs:moved g(moved f xs)=moved(comp f g)xs.
Proof. unfold moved;rewrite map_map;apply map_ext;apply sq. Qed.
Definition K L:=Stabilizer.carrier L.
Definition guard L {n}(a:term n):=Virtual.test(K L)a.
Definition head L {n}(c x:term n):=existential(conjunction(guard L(variable fzero))
 (row(trename fsucc x)(variable fzero)(trename fsucc c))).
Definition tail L {n}(c s:term n):=existential(conjunction(guard L(variable fzero))
 (row(variable fzero)(trename fsucc s)(trename fsucc c))).
Lemma projections L {n} G (x s:term n)(hx:derives G(guard L x))(hs:derives G(guard L s)):
 derives G(head L(cons x s)x) /\ derives G(tail L(cons x s)s).
Proof.
 split;[apply (existential_intro _ _ _ s)|apply (existential_intro _ _ _ x)];
 unfold instantiate,guard,row;cbn [fsubst tsubst fin_match cons];rewrite Virtual.test_sub;
 cbn [tsubst fin_match];rewrite ?instance_shift_term;apply conjunction_intro;try assumption;apply equality_refl.
Qed.
Lemma project L {n} G (x s a b:term n)
 (X:derives G(guard L x))(S':derives G(guard L s))(A:derives G(guard L a))(B:derives G(guard L b))
 (same:derives G(equal(cons x s)(cons a b))):
 derives G(conjunction(equal x a)(equal s b)).
Proof.
 eapply implication_elim;[|exact same].
 apply (Laws.apply_rule L G x s a b Laws.inject);
 apply (Stabilizer.original false (Stabilizer.base L)),(Stabilizer.original true (Stabilizer.additive L));assumption.
Qed.
Print Assumptions projections.
Print Assumptions project.
