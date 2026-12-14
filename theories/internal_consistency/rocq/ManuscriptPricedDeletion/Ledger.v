(** Raw substitution and proof substitution each pay once for the body height. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptPricedDeletion Require SmallTable.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Definition cut_height:=Double.score.
Definition height d h:=Double.score(cut_height d h)h.
Definition payload d h:=Q(cut_height d h).
Definition width d h:=it 256(height d h).
Lemma width_ren d h f:rn f(width d h)=width(rn f d)(rn f h).
Proof. unfold width;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Record inputs G(a:env)d h:Type:=Inputs{
 operand_key:le G(a 10)(Q d);operand_full:le G(a 11)(Q d);operand_marks:le G(a 12)(Q d);
 body_key:le G(a 5)(Q h);body_full:le G(a 6)(Q h);body_marks:le G(a 7)(Q h);family:le G(a 8)(Q h)}.
Lemma move G J f a d h(m:moves G J f)(v:inputs G a d h):inputs J(mapped(rn f)a)(rn f d)(rn f h).
Proof. destruct v as [a0 a1 a2 a3 a4 a5 a6];constructor;first[exact(m _ a0)|exact(m _ a1)|exact(m _ a2)|exact(m _ a3)|exact(m _ a4)|exact(m _ a5)|exact(m _ a6)]. Qed.
Lemma budget G a d h S (sizes:inputs G a d h)(table:derives G(Rewrite.table(width d h)S)):
 SmallTable.budget G(height d h)(width d h)S(payload d h)(a 10)(a 5)(cut_height d h)h.
Proof.
 constructor;[exact table|apply reflexive|apply(ArithmeticTermTowerBounds.height_monotone 2 32 ltac:(lia))|apply reflexive| |exact(body_key _ _ _ _ sizes)].
 eapply transitive;[exact(operand_key _ _ _ _ sizes)|apply Double.mono,Double.operand].
Qed.
Lemma with_table G d h Z
 (use:forall J f,moves G J f->forall S,derives J(Rewrite.table(width(rn f d)(rn f h))S)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply ex_elim;[exact(Rewrite.build G(width d h))|].
 match goal with |-derives (?A :: ?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
    pose(table:=and_right _ _ _(here L A)) end.
 apply(use _ _ m(Var 0));rewrite <-width_ren;exact table.
Qed.
Print Assumptions with_table.
Print Assumptions budget.
