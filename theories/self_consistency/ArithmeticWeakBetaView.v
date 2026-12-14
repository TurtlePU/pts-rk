(** A weak step from a literal beta redex yields the actual ORIGINAL
    Substitute fact. The alternative function-position clause is internally
    refuted by the already proved absence of a weak step from a lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedInversion.
Module ArithmeticWeakBetaView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalizedInversion.ArithmeticNormalizedInversion.
Definition beta_branch G V R m T n k a b u d v : branch target_beta G V R m T n
  (query WeakTarget [k;binary TApp (binary TLam a b) u;d;v])
  (ArithmeticCheckerFacts.fact R m Substitute [Zero;u;b;v]).
Proof.
  unfold branch,raise;rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C target_beta R m T n (slot WeakTarget)
      [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6]
      [k;binary TApp (binary TLam a b) u;d;v] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_beta R m T n (slot WeakTarget)
      [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6]
      [k;binary TApp (binary TLam a b) u;d;v] 3 eq_refl (here _ _)) as HO;
    pose proof (external_premise C target_beta R m T n
      (query WeakTarget [k;binary TApp (binary TLam a b) u;d;v]) 3 Substitute
      [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
  cbn [nth] in HI,HO;unfold up in HI;rewrite !binary_rename in HI.
  eapply transport;[|exact HS].
  split;[apply eq_reflexivity|].
  split;[eapply binary_second;exact HI|].
  split;[eapply binary_second;eapply binary_first;exact HI|].
  split;[exact HO|exact tt].
Defined.
Definition function_rejects_beta G V R m T n k a b u d v (HL:derives G (model V R m T n)) :
  branch target_function G V R m T n (query WeakTarget [k;binary TApp (binary TLam a b) u;d;v])
    (ArithmeticCheckerFacts.fact R m Substitute [Zero;u;b;v]).
Proof.
  pose proof (push 5 V G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>
    pose proof (argument C target_function R m T n (slot WeakTarget)
      [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)]
      [k;binary TApp (binary TLam a b) u;d;v] 1 eq_refl (here _ _)) as HI;
    pose proof (recursive_premise C target_function R m T n
      (query WeakTarget [k;binary TApp (binary TLam a b) u;d;v]) 0 (slot WeakTarget)
      [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HF
  end.
  cbn [nth] in HI;unfold up in HI;rewrite !binary_rename in HI.
  eapply weak_no_lambda;[apply under;exact Hmodel|].
  eapply transport;[|exact HF].
  split;[apply eq_reflexivity|].
  split;[eapply binary_first;exact HI|].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition beta_view G V R m T n k a b u d v (HL:derives G (model V R m T n))
  (HF:derives G (fact T n WeakTarget [k;binary TApp (binary TLam a b) u;d;v])) :
  derives G (ArithmeticCheckerFacts.fact R m Substitute [Zero;u;b;v]).
Proof.
  eapply cases;[|exact HL|exact HF].
  split;[apply beta_branch|split;[apply function_rejects_beta;exact HL|exact tt]].
Defined.
End ArithmeticWeakBetaView.
Print Assumptions ArithmeticWeakBetaView.beta_view.
