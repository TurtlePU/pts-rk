(** Each valuation returns a signed original term. The stamp bound is chosen
    with the matrix, before the values or the truth of a subformula are known. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax DirectRFunctionalTranslation.
From Pi1Limits Require Import GroundDegreeShape GroundProofArguments GroundBinderMatrix.
From Pi1Limits Require GroundBinderProposition GroundBinderEvaluated GroundBinderEstimate
 GroundBinderLiteral GroundBinderValue GroundProofAtoms GroundProofMatrix GroundProofSubstitution.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Record result {n} (p:formula n)(v:Fin n->nat)(c:nat):=Result {
 bit:bool;term:Term nat 0;
 correct:bit=true <-> GroundProofMatrix.truth p v;
 typed:Typed ε term(translate_formula(signed bit p)(digits v));
 paid:stamp term<=c }.
Arguments Result {_ _ _ _} _ _ _ _ _.
Arguments bit {_ _ _ _} _.
Arguments term {_ _ _ _} _.
Arguments correct {_ _ _ _} _.
Arguments typed {_ _ _ _} _.
Arguments paid {_ _ _ _} _.
Definition program {n} (p:formula n):=sigT(fun c:nat=>forall v,result p v c).

Definition bottom n:program(@falsity n).
Proof.
 exists(stamp(lam Bottom(@V0 0)));intro v.
 refine(Result false (lam Bottom V0) _ _ (Nat.le_refl _)).
 - split;[discriminate|contradiction].
 - change(Typed ε (lam Bottom V0)(Arrow(lift_closed Bottom)(lift_closed Bottom))).
   rewrite lift_closed_zero;apply(tLam bottom_formation);exact(tV(ε & Bottom)fzero).
Defined.

Definition compound {n} (p q:formula n)(l:program p)(r:program q) imp:
 program(GroundBinderProposition.connective imp p q).
Proof.
 destruct l as[cl L],r as[cr R].
 set(c:=Nat.max(cl+cr)(GroundBinderProposition.ceiling imp p q));exists c;intro v.
 set(a:=L v);set(b:=R v);set(u:=bit a);set(w:=bit b).
 assert(ca:stamp(term a)<=c)by(pose proof(paid a);unfold c;lia).
 assert(cb:stamp(term b)<=c)by(pose proof(paid b);unfold c;lia).
 destruct(GroundBinderProposition.construct imp u w p q v(term a)(term b)c
    (conj(typed a)ca)(conj(typed b)cb)(Nat.le_max_r _ _)) as[ty fee].
 refine(Result _ _ _ ty fee).
 unfold GroundBinderProposition.bit,GroundBinderProposition.connective.
 destruct imp;cbn [GroundProofMatrix.truth];[rewrite implb_true_iff|rewrite andb_true_iff];unfold u,w;now rewrite !correct.
Defined.
Fixpoint largest n:(Fin n->nat)->nat:=
 match n with 0=>fun _=>0 | S k=>fun v=>Nat.max(v fzero)(largest k (fun j=>v(fsucc j)))end.
Lemma largest_ok n v i:v i<=largest n v.
Proof. revert v i;induction n;intros v i;[inversion i|]. dependent elimination i as[fzero|fsucc i];cbn [largest];
 [apply Nat.le_max_l|exact(Nat.le_trans _ _ _ (IHn (fun i=>v(fsucc i))i)(Nat.le_max_r _ _))]. Qed.
Definition push {n}(v:Fin n->nat) i:=GroundProofSubstitution.add_digit v i.
Lemma instance {n}(p:formula(S n)) v i:
 translate_formula p(digits(push v i))=translate_formula p(fin_match(lift_closed(Codes.numeral i))(@digits 0 n v)).
Proof. apply FunctionalTranslation.formula_ext;intro j;dependent elimination j;reflexivity. Qed.
Definition maximum f N:=fold_right Nat.max 0(map f(seq 0(S N))).
Lemma maximum_ok f i N:i<=N->f i<=maximum f N.
Proof. intro hi;apply GroundBinderEstimate.max_member,in_map,in_seq;lia. Qed.
Print Assumptions compound.
