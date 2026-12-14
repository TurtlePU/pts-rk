(** Classical case analysis is a rule of the object Hilbert calculus. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories TheoryHilbertContext LogicalCertificates TheoryPropositionalSeeds.
Import ListNotations.
Unset Implicit Arguments.
Section Proofs.
Variable T:theory.
Local Abbreviation D := (theory_context_derives T).
Local Abbreviation wf p := (formula_wf T p=true).
Lemma lift G p (h:D G p) : forall H,incl G H -> D H p.
Proof.
 induction h;intros H' inc.
 - now apply TC_theorem.
 - apply TC_assumption;auto.
 - eapply TC_mp;[apply IHh1|apply IHh2];assumption.
 - apply TC_generalize,IHh;intros x mem;apply in_map_iff in mem as [a [<- old]];apply in_map,inc,old.
Qed.
Lemma push G a p : D G p -> D (a::G) p.
Proof. intro h;apply(lift _ _ h);intros b member;now right. Qed.
Lemma top G a : wf a -> D(a::G)a.
Proof. intro ok;apply TC_assumption;[now left|exact ok]. Qed.
Lemma contra G a (yes:D G a)(no:D G(Not a)) : D G theory_false.
Proof. eapply TC_mp;[eapply TC_mp;[apply TC_theorem, theory_provable_not_imfalse;exact(theory_context_language yes)|exact no]|exact yes]. Qed.
Lemma deny G a (ok:wf a) (bad:D(a::G)theory_false) : D G(Not a).
Proof. eapply TC_mp;[apply TC_theorem,theory_provable_imfalse_not;exact ok|now apply theory_context_deduction]. Qed.
Lemma absurd G a : wf a -> D G theory_false -> D G a.
Proof. intros ok h;eapply TC_mp;[apply TC_theorem,theory_provable_explosion;exact ok|exact h]. Qed.
Lemma split_case G a q (wa:wf a)(wq:wf q)
 (left:D(a::G)q)(right:D(Not a::G)q):D G q.
Proof.
 eapply TC_mp;[apply TC_theorem;exact(theory_provable_peirce T q theory_false wq eq_refl)|].
 apply theory_context_deduction;[cbn;now rewrite wq|].
 apply TC_mp with (p:=Not a).
 - apply push,theory_context_deduction;[exact wa|exact right].
 - apply deny;[exact wa|]. eapply TC_mp.
   + apply push,top;cbn;now rewrite wq.
   + apply TC_mp with (p:=a).
     * apply push,push,theory_context_deduction;assumption.
     * now apply top.
Qed.
Definition eqv i j := Eq(Var i)(Var j).
Lemma refl G i : D G(eqv i i).
Proof. apply TC_theorem;exact (D_Ax (LEqRefl (Var i)) eq_refl). Qed.
Lemma euclid G i j k : D G(eqv i j)->D G(eqv i k)->D G(eqv j k).
Proof.
 intros l r;eapply TC_mp;[eapply TC_mp;[apply TC_theorem;exact(D_Ax(LEqEuclid (Var i)(Var j)(Var k))eq_refl)|exact l]|exact r].
Qed.
Lemma sym G i j :D G(eqv i j)->D G(eqv j i).
Proof. intro h;exact(euclid G i j i h (refl G i)). Qed.
Definition lit b a := if b:bool then a else Not a.
Lemma flip G b i j : D G(lit b(eqv i j))->D G(lit b(eqv j i)).
Proof. destruct b;cbn;[apply sym|intro neg;apply deny;[reflexivity|eapply contra;[apply sym,top;reflexivity|apply push;exact neg]]]. Qed.
Lemma relay G b i j k : D G(eqv i j) -> D G(lit b(eqv j k)) -> D G(lit b(eqv i k)).
Proof.
 intros e;destruct b;cbn;intro h;[eapply euclid;[apply sym;exact e|exact h]|].
 apply deny;[reflexivity|]. apply (contra _ (eqv j k));[eapply euclid;[apply push;exact e|apply top;reflexivity]|now apply push].
Qed.
End Proofs.
Print Assumptions split_case.
Print Assumptions relay.
