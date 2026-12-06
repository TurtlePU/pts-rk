(** Inspect the exact first-order formula underneath the PTS classifier.
    The three outer parameters are unbounded. Both the guard and the
    conclusion have bounded arithmetic matrices, including the table lookup. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Import Theories.
From ModelData Require Lookup.
From Uniform Require Language Certificates.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Hw Require FullNATInterpretation.
Module F := DirectRFirstOrder.FirstOrder.
Module FS := DirectRFunctionalSyntax.FunctionalSyntax.
Module H := Hw.Syntax.
Unset Implicit Arguments.

Inductive bounded_fo {n}:F.formula n->Prop :=
| atom_eq a b:bounded_fo (F.equal a b)
| atom_le a b:bounded_fo (F.less_equal a b)
| bottom:bounded_fo F.falsity
| implies p q:bounded_fo p->bounded_fo q->bounded_fo(F.implication p q)
| both p q:bounded_fo p->bounded_fo q->bounded_fo(F.conjunction p q)
| all_below bound p:@bounded_fo (S n) p->
  bounded_fo(F.universal(F.implication(F.less_equal(F.variable fzero)(Reading.raise bound))p))
| some_below bound p:@bounded_fo (S n) p->
  bounded_fo(F.existential(F.conjunction(F.less_equal(F.variable fzero)(Reading.raise bound))p)).

Lemma row n (c b x y:F.term n):bounded_fo(Lookup.row c b x y).
Proof.
 unfold Lookup.row,Lookup.template,Certificates.row,Language.witness.
 cbn [Language.fm Language.tm Language.up Language.set Lookup.slots].
 apply (some_below b);constructor.
Qed.
Lemma read n (top c b env:F.term n) p:bounded_fo(Reading.read top c b env p).
Proof.
 revert n top c b env;induction p;intros;cbn [Reading.read];try apply row.
 - constructor;auto.
 - constructor;[auto|constructor].
 - constructor;auto.
Qed.
Lemma test n (top c b env:F.term n) g:bounded_fo(Reading.test top c b env g).
Proof.
 revert n top c b env;induction g;intros;cbn [Reading.test];[apply read|constructor;auto|constructor;auto].
Qed.

Definition lift {n}(v:Fin n->H.term):Fin(S n)->H.term :=
 fin_match (H.Var 0) (fun i=>H.ren_term S(v i)).
Fixpoint tm {n}(v:Fin n->H.term)(t:F.term n):H.term :=
 match t with F.variable i=>v i | F.zero=>zero | F.successor a=>succ(tm v a)
 | F.addition a b=>add(tm v a)(tm v b) | F.multiplication a b=>mul(tm v a)(tm v b) end.
Lemma shift_tm n (v:Fin n->H.term) t:
 tm (lift v) (Reading.raise t)=H.ren_term S(tm v t).
Proof. unfold Reading.raise;induction t;cbn [FS.trename tm];try reflexivity;rewrite ?IHt,?IHt1,?IHt2;reflexivity. Qed.

(** For a conjunction under an existential, use the classically equivalent
    form ¬∀x(A→¬B). The bounded-quantifier test then sees its bound. *)
Fixpoint fm {n}(v:Fin n->H.term)(p:F.formula n):H.formula :=
 match p with F.equal a b=>H.Eq(tm v a)(tm v b) | F.less_equal a b=>le(tm v a)(tm v b)
 | F.falsity=>H.Not(H.Eq zero zero) | F.implication a b=>H.Imp(fm v a)(fm v b)
 | F.conjunction a b=>H.And(fm v a)(fm v b) | F.disjunction a b=>H.Or(fm v a)(fm v b)
 | F.universal a=>H.All(fm (lift v)a)
 | F.existential (F.conjunction a b)=>H.Not(H.All(H.Imp(fm(lift v)a)(H.Not(fm(lift v)b))))
 | F.existential a=>H.Ex(fm(lift v)a) end.
Lemma bounded_fm n p (yes:@bounded_fo n p):forall v,bounded(fm v p).
Proof.
 induction yes;intro v;cbn [fm].
 - constructor.
 - constructor.
 - repeat constructor.
 - constructor;auto.
 - unfold H.And;repeat constructor;auto.
 - rewrite shift_tm;apply B_All;[apply H.occurs_term_ren_S|auto].
 - rewrite shift_tm;constructor;apply B_All;[apply H.occurs_term_ren_S|constructor;auto].
Qed.

Definition body (g:Reading.guard) p : F.formula 3 :=
 let top:=F.variable(fsucc(fsucc fzero)) in let c:=F.variable(fsucc fzero) in let b:=F.variable fzero in
 F.implication(Reading.test top c b F.zero g)(Reading.read top c b F.zero p).
Theorem literal_three g p :
 Reading.close g p=F.universal(F.universal(F.universal(body g p))).
Proof. reflexivity. Qed.
Lemma body_bound g p:bounded_fo(body g p).
Proof. unfold body;constructor;[apply test|apply read]. Qed.
Lemma term_language n (v:Fin n->H.term) (ok:forall i,term_wf TEA(v i)=true) t:
 term_wf TEA(tm v t)=true.
Proof. induction t;cbn;auto;now rewrite ?IHt,?IHt1,?IHt2. Qed.
Lemma lifted n (v:Fin n->H.term) (ok:forall i,term_wf TEA(v i)=true):
 forall i,term_wf TEA(lift v i)=true.
Proof. intro i;dependent elimination i;cbn [lift fin_match];[reflexivity|rewrite term_wf_ren;apply ok]. Qed.
Lemma wf_bounded n p (yes:@bounded_fo n p):forall v,(forall i,term_wf TEA(v i)=true)->formula_wf TEA(fm v p)=true.
Proof.
 induction yes;intros v ok;cbn [fm formula_wf H.And le].
 all:repeat rewrite ?term_language by (auto using lifted).
 all:rewrite ?IHyes1,?IHyes2,?IHyes by (auto using lifted);try reflexivity.
Qed.
Theorem delta_matrix phi margin stage v (env:forall i,term_wf TEA(v i)=true):
 delta0b TEA(fm v(body(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi)))=true.
Proof. apply delta0b_correct;split;[apply wf_bounded;[apply body_bound|exact env]|apply bounded_fm,body_bound]. Qed.
Print Assumptions literal_three.
Print Assumptions delta_matrix.
