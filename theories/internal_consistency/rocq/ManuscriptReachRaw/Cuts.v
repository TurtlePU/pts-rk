(** Three independent existential outputs in the identical original table.
    The full subject and classifier share the same replacement; the marker
    is substituted with the replacement's marker. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticProjectedRawInput ArithmeticExistingRawSubstitution
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticSourceStageSelection.
From ManuscriptPassRounds Require Import RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation res:=ArithmeticExistingRawSubstitution.result.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition width B:=it 153 B.
Definition results W R (a:env):=And(res W R Zero(a 1)(a 3))
 (And(res W R Zero(a 2)(a 4))(res W R Zero(a 1)(a 5))).
Definition rows W R(a:env)s h T:=And(fact R(Succ W)Substitute[Zero;a 1;a 3;s])
 (And(fact R(Succ W)Substitute[Zero;a 2;a 4;h])(fact R(Succ W)Substitute[Zero;a 1;a 5;T])).
Definition scopes G(a:env):=(sc G(a 0)(a 1)*sc G(a 0)(a 2)*sc G(Succ(a 0))(a 3)*
 sc G(Succ(a 0))(a 4)*sc G(Succ(a 0))(a 5))%type.
Lemma make G B R a (raw:derives G(model(width B)R(Succ(width B))))
 (scope:scopes G a)(fit:forall i,i<6->derives G(Le(a i)B)):derives G(results(width B)R a).
Proof.
 destruct scope as [[[[u m]s]h]T]. unfold results;repeat apply and_intro;
 eapply ArithmeticProjectedRawInput.choose with(n:=a 0);try assumption;try apply zero;apply fit;repeat constructor.
Qed.
Lemma results_ren W R a f:rename_formula f(results W R a)=results(rn f W)(rn f R)(act f a).
Proof. unfold results;cbn [rename_formula];rewrite !ArithmeticExistingRawSubstitution.result_rename;reflexivity. Qed.

Theorem read G W R a Z (got:derives G(results W R a))
 (use:forall J f,mv G J f->forall s h T,derives J(rows(rn f W)(rn f R)(act f a)s h T)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(first:=and_left _ _ _ got).
 eapply ex_elim;[exact first|];match goal with |-derives (?A::?L) _=>
 pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(s:=and_right _ _ _(here L A))end.
 pose proof(m _ got)as rs;rewrite results_ren in rs.
 eapply ex_elim;[exact(and_left _ _ _(and_right _ _ _ rs))|];match goal with |-derives (?A::?L) _=>
 match type of rs with derives ?J _=>pose(l:=ArithmeticSourceModelWitnesses.under_binder J A)end;pose(h:=and_right _ _ _(here L A))end.
 pose proof(l _ rs)as rr;rewrite results_ren in rr.
 eapply ex_elim;[exact(and_right _ _ _(and_right _ _ _ rr))|];match goal with |-derives (?A::?L) _=>
 match type of rr with derives ?J _=>pose(k:=ArithmeticSourceModelWitnesses.under_binder J A)end;pose(T:=and_right _ _ _(here L A))end.
 unfold shift_formula;rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 apply(use _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m l) k)
  (Var 2)(Var 1)(Var 0)).
 pose proof(k _ (l _ s))as S0;rewrite !fact_rename in S0.
 pose proof(k _ h)as H0;rewrite fact_rename in H0.
 unfold rows,mapped;refine(and_intro _ _ _ _ (and_intro _ _ _ _ _));
 cbn [map rename_term] in *;unfold shift_term,mapped in *;
 repeat rewrite rename_term_comp in *;assumption.
Qed.
Print Assumptions make.
Print Assumptions read.
