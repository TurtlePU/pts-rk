(** Borrow the supplied argument observation at a substituted variable
    in the finite EA checker. The operand and result token are arbitrary. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticPairDeductions
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticHornProofs ArithmeticClauseFormula ArithmeticFactTransport ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainDeductions ArithmeticScopeConstructors
 ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticCallBounds ArithmeticNaturalFunctionality ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticPositiveClosureSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases ArgumentSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticDomainDeductions.ArithmeticDomainDeductions.

Lemma read_variable G V W R H a E j i q d
 (Original : derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (M : derives G (ObservationProgram.model V R (Succ W) H))
 (I : derives G (fact R (Succ W) Natural [j;i]))
 (O : derives G (observes V H a E (unary TVar j) q d)) :
 derives G (fact H (Succ V) Lookup [E;i;q]).
Proof.
  eapply ObservationProgram.inversion; [exact M|exact O|].
  cbn [heads branches]; repeat split; unfold branch.
  all: try solve [apply false_elim; eapply ArithmeticTreeDeductions.unary_distinct;
                   [|ObservationCases.read_field 2]; discriminate].
  pose proof (ArithmeticBoundedQuantifierBlocks.push 5 V G _ Original) as Raw.
  pose proof (ArithmeticBoundedQuantifierBlocks.push 5 V G _ I) as Num.
  unfold raise in Raw,Num |- *; rewrite ArithmeticCheckerFacts.model_rename in Raw;
    rewrite fact_rename in Num |- *; cbn [map] in Num |- *.
  set (f := fun z => 5+z).
  match goal with |- derives ?C _ =>
    assert (idx : derives C (fact (rename_term f R) (Succ (rename_term f W)) Natural [rename_term f j;Var 4])) end.
  { eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 2;Var 4]).
    - split; [eapply ArithmeticTreeDeductions.unary_injective; read_field 2|split; [apply eq_reflexivity|exact tt]].
    - eapply (external_premise _ var_rule R (Succ W) H (Succ V) (invoke Tree [a;E;unary TVar j;q;d])
        0 Natural [Var 2;Var 4]); [cbn;lia|reflexivity|apply here]. }
  eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1;Var 4;Var 3]).
  - split; [read_field 1|split; [|split; [read_field 3|exact tt]]].
    eapply ArithmeticNaturalFunctionality.natural_unique; [apply under; exact Raw|exact idx|apply under;exact Num].
  - eapply (recursive_premise _ var_rule R (Succ W) H (Succ V) (invoke Tree [a;E;unary TVar j;q;d])
      0 Lookup [Var 1;Var 4;Var 3]); [cbn;lia|reflexivity|apply here].
Qed.

Theorem variable_cut G V W R H a E u q xs ds j db
 (Original : derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (M : derives G (ObservationProgram.model V R (Succ W) H))
 (Index : derives G (fact R (Succ W) Natural [j;Zero]))
 (Body : derives G (observes V H a (binary GExtend E xs) (unary TVar j) q db))
 (Args : derives G (fact H (Succ V) Children [a;E;u;xs;ds])) :
 derives G (found V H a E u q).
Proof.
  eapply select_argument; [exact M| |exact Args].
  eapply newest; [exact M|eapply read_variable; eassumption].
Qed.

Print Assumptions read_variable.
Print Assumptions variable_cut.

Definition lambda_body G V R m H a E A b xs q d
 (M : derives G (ObservationProgram.model V R m H))
 (O : derives G (observes V H a E (binary TLam A b) (pair_term xs q) d)) :
 derives G (found V H a (binary GExtend E xs) b q).
Proof.
  eapply ObservationProgram.inversion; [exact M|exact O|].
  cbn [heads branches]; repeat split; unfold branch.
  all: try solve [apply false_elim; eapply ArithmeticTreeDeductions.unary_distinct;
                    [|read_field 2]; discriminate].
  unfold raise; rewrite found_rename,ArithmeticBinaryConstructors.binary_rename.
  apply (offer _ _ _ _ _ _ _ (Var 6)).
  eapply (ArithmeticFactTransport.transport _ _ _ _
    [Var 0;binary GExtend (Var 1) (Var 4);Var 3;Var 5;Var 6]).
  - split; [read_field 0|split].
    + apply ArithmeticBinaryConstructors.binary_equal;
        [read_field 1|eapply ArithmeticPairDeductions.first; read_field 3].
    + split; [eapply ArithmeticBinaryConstructors.binary_second; read_field 2|].
      split; [eapply ArithmeticPairDeductions.second; read_field 3|split;[apply eq_reflexivity|exact tt]].
  - eapply (recursive_premise _ lam_rule R m H (Succ V) (invoke Tree [a;E;binary TLam A b;pair_term xs q;d])
      0 Tree [Var 0;binary GExtend (Var 1) (Var 4);Var 3;Var 5;Var 6]); [cbn;lia|reflexivity|apply here].
Defined.

Definition apply_bound_variable G V W R H a E A u j q xs df ds
 (Raw : derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (M : derives G (ObservationProgram.model V R (Succ W) H))
 (I : derives G (fact R (Succ W) Natural [j;Zero]))
 (F : derives G (observes V H a E (binary TLam A (unary TVar j)) (pair_term xs q) df))
 (U : derives G (fact H (Succ V) Children [a;E;u;xs;ds])) :
 derives G (found V H a E u q).
Proof.
  pose proof (renaming _ _ S Raw) as R1; rewrite ArithmeticCheckerFacts.model_rename in R1.
  pose proof (renaming _ _ S M) as M1; rewrite ArgumentSelection.model_rename in M1.
  pose proof (renaming _ _ S I) as I1; rewrite fact_rename in I1.
  pose proof (renaming _ _ S U) as U1; rewrite fact_rename in U1.
  eapply ex_elim; [eapply lambda_body; [exact M|exact F]|].
  unfold shift_formula; rewrite found_rename; eapply variable_cut;
    [apply under; exact R1|apply under; exact M1|apply under; exact I1|eapply and_right; apply here|apply under;exact U1].
Defined.

Theorem identity_redex G V W R H a E A u j q d
 (Raw : derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (M : derives G (ObservationProgram.model V R (Succ W) H))
 (I : derives G (fact R (Succ W) Natural [j;Zero]))
 (O : derives G (observes V H a E (binary TApp (binary TLam A (unary TVar j)) u) q d)) :
 derives G (found V H a E u q).
Proof.
  eapply ObservationProgram.inversion; [exact M|exact O|].
  cbn [heads branches]; repeat split; unfold branch.
  all: try solve [apply false_elim; eapply ArithmeticTreeDeductions.unary_distinct;
                   [|read_field 2]; discriminate].
  pose proof (ArithmeticBoundedQuantifierBlocks.push 8 V G _ Raw) as R1.
  pose proof (ArithmeticBoundedQuantifierBlocks.push 8 V G _ M) as M1.
  pose proof (ArithmeticBoundedQuantifierBlocks.push 8 V G _ I) as I1.
  unfold raise in R1,M1,I1 |- *.
  rewrite ArithmeticCheckerFacts.model_rename in R1; rewrite ArgumentSelection.model_rename in M1;
    rewrite fact_rename in I1; rewrite found_rename.
  set (f := fun z => 8+z).
  eapply apply_bound_variable with (xs:=Var 5) (df:=Var 6) (ds:=Var 7)
    (A:=rename_term f A) (j:=rename_term f j);
    [apply under; exact R1|apply under;exact M1|apply under;exact I1| |].
  - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 2;pair_term (Var 5) (Var 4);Var 6]).
    + split; [read_field 0|split; [read_field 1|split]].
      * eapply ArithmeticBinaryConstructors.binary_first; read_field 2.
      * split; [apply ArithmeticCallCongruence.pair_equal; [apply eq_reflexivity|read_field 3]|].
        split; [apply eq_reflexivity|exact tt].
    + eapply (recursive_premise _ app_rule R (Succ W) H (Succ V)
        (invoke Tree [a;E;binary TApp (binary TLam A (unary TVar j)) u;q;d])
        1 Tree [Var 0;Var 1;Var 2;pair_term (Var 5) (Var 4);Var 6]); [cbn;lia|reflexivity|apply here].
  - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 3;Var 5;Var 7]).
    + split; [read_field 0|split; [read_field 1|split]].
      * eapply ArithmeticBinaryConstructors.binary_second; read_field 2.
      * repeat split; apply eq_reflexivity.
    + eapply (recursive_premise _ app_rule R (Succ W) H (Succ V)
        (invoke Tree [a;E;binary TApp (binary TLam A (unary TVar j)) u;q;d])
        2 Children [Var 0;Var 1;Var 3;Var 5;Var 7]); [cbn;lia|reflexivity|apply here].
Qed.

Print Assumptions lambda_body.
Print Assumptions identity_redex.
