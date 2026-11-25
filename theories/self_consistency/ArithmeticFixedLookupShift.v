(** Eliminate a temporary lookup table and reconstruct the result in the
    prescribed worker using only shifted-list and index field bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryConstructors ArithmeticEnvironmentLookupShiftSyntax ArithmeticEnvironmentLookupShiftConstruction
 ArithmeticEnvironmentLookupShift ArithmeticEnvironmentLookupReconstruction ArithmeticLiftedEnvironmentSyntax
 ArithmeticBinaryConstructors ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDomainDeductions.
Module ArithmeticFixedLookupShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
 ArithmeticEnvironmentLookupShiftSyntax.ArithmeticEnvironmentLookupShiftSyntax
 ArithmeticEnvironmentLookupShiftConstruction.ArithmeticEnvironmentLookupShiftConstruction
 ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticEnvironmentLookupShiftSyntax.ArithmeticEnvironmentLookupShiftSyntax.
Import ArithmeticCallBounds.ArithmeticCallBounds.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Definition export_value G V R d T Y S e U B F i u v
 (MT:derives G (model V R d T (Succ V))) (MU:derives G (model Y S e U (Succ Y)))
 (CY:derives G (Le (limit B) Y)) (BF:derives G (Le F B)) (BI:derives G (Le i B))
 (HG:derives G (fact T (Succ V) EnvGet [F;i;v]))
 (HS:derives G (ArithmeticCheckerFacts.fact R d Shift [Zero;u;v])) :
 derives G (certificate B R d Y U F i u).
Proof.
 assert (BV:derives G (Le v B)).
 { eapply transitive;[apply forget_successor;exact (ArithmeticEnvironmentLookupReconstruction.value_bound G V R d T F i v MT HG)|exact BF]. }
 eapply introduce;[exact BV| |exact HS].
 exact (ArithmeticEnvironmentLookupReconstruction.reconstruct G V R d T Y S e U F i v MT MU HG
  (head_bound G B Y F i v BF BI BV CY)).
Defined.
Definition export_result G V R d T Y S e U B L F i u
 (MT:derives G (model V R d T (Succ V))) (MU:derives G (model Y S e U (Succ Y)))
 (CY:derives G (Le (limit B) Y)) (BF:derives G (Le F B)) (BI:derives G (Le i B))
 (HR:derives G (certificate L R d V T F i u)) : derives G (certificate B R d Y U F i u).
Proof.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ Datatypes.S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S BF) as PF;cbn [rename_formula] in PF.
 pose proof (renaming _ _ Datatypes.S BI) as PI;cbn [rename_formula] in PI.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite certificate_rename.
 eapply export_value;[relax PT|relax PU|relax PC|relax PF|relax PI|
  eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition from_models G W R d T Y S e U B E F i u V
 (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y S e U (Succ Y)))
 (MV:derives G (model (limit W) R d V (Succ (limit W))))
 (CY:derives G (Le (limit B) Y)) (BF:derives G (Le F B)) (BI:derives G (Le i B))
 (HS:derives G (fact T (Succ W) EnvShift [E;F]))
 (HG:derives G (fact T (Succ W) EnvGet [E;i;u])) : derives G (certificate B R d Y U F i u).
Proof.
 exact (export_result G (limit W) R d V Y S e U B W F i u MV MU CY BF BI
  (ArithmeticEnvironmentLookupShift.lookup_transport G W R d T (limit W) V E F i u MT MV (reflexive G _) HS HG)).
Defined.
Definition construct G W R d T Y S e U B E F i u
 (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y S e U (Succ Y)))
 (CY:derives G (Le (limit B) Y)) (BF:derives G (Le F B)) (BI:derives G (Le i B))
 (HS:derives G (fact T (Succ W) EnvShift [E;F]))
 (HG:derives G (fact T (Succ W) EnvGet [E;i;u])) : derives G (certificate B R d Y U F i u).
Proof.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ Datatypes.S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S BF) as PF;cbn [rename_formula] in PF.
 pose proof (renaming _ _ Datatypes.S BI) as PI;cbn [rename_formula] in PI.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map] in PS.
 pose proof (renaming _ _ Datatypes.S HG) as PG;rewrite fact_rename in PG;cbn [map] in PG.
 pose proof (ArithmeticHereditaryFacts.exists_model G (limit W) R d (Succ (limit W))) as HExists.
 unfold BEx,shift_term in HExists;cbn [rename_term] in HExists;rewrite ?limit_rename in HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite certificate_rename.
 eapply (from_models _ (shift_term W) (shift_term R) (shift_term d) (shift_term T)
  (shift_term Y) (shift_term S) (shift_term e) (shift_term U) (shift_term B)
  (shift_term E) (shift_term F) (shift_term i) (shift_term u) (Var 0));
 [relax PT|relax PU|eapply and_right;apply here|relax PC|relax PF|relax PI|relax PS|relax PG].
Defined.
Definition fixed G W R d T B E F i u
 (MT:derives G (model W R d T (Succ W)))
 (HC:derives G (Le (limit B) W)) (BF:derives G (Le F B)) (BI:derives G (Le i B))
 (HS:derives G (fact T (Succ W) EnvShift [E;F]))
 (HG:derives G (fact T (Succ W) EnvGet [E;i;u])) : derives G (certificate B R d W T F i u).
Proof. exact (construct G W R d T W R d T B E F i u MT MT HC BF BI HS HG). Defined.
Definition lifted_lookup G W R d T B E F i u
 (MT:derives G (model W R d T (Succ W)))
 (HC:derives G (Le (limit B) W)) (BF:derives G (Le (lifted F) B)) (BI:derives G (Le (Succ i) B))
 (HS:derives G (fact T (Succ W) EnvShift [E;F]))
 (HG:derives G (fact T (Succ W) EnvGet [E;i;u])) : derives G (certificate B R d W T (lifted F) (Succ i) u).
Proof.
 eapply successor_value;[exact MT|exact HC|exact BF|exact BI|].
 eapply fixed;[exact MT|exact HC| |apply forget_successor;exact BI|exact HS|exact HG].
 eapply transitive;[apply forget_successor,first_bound|exact BF].
Defined.
Definition fresh_lookup G W R d T B F (MT:derives G (model W R d T (Succ W)))
 (HC:derives G (Le (limit B) W)) (BF:derives G (Le (lifted F) B)) :
 derives G (fact T (Succ W) EnvGet [lifted F;Zero;unary TVar (nc 0)]).
Proof.
 eapply ArithmeticHereditaryConstructors.get_zero;[exact MT|].
 eapply head_bound;[exact BF|apply zero| |exact HC].
 eapply transitive;[apply forget_successor,second_bound|exact BF].
Defined.
Definition helper_storage W:=ArithmeticFiniteSetActions.capacity (Succ (limit W)).
Lemma helper_storage_subst W f : subst_term f (helper_storage W)=helper_storage (subst_term f W).
Proof. unfold helper_storage,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite limit_subst;reflexivity. Qed.
Definition helper_height:=ArithmeticTermTowerBounds.height (helper_storage (Var 0)).
Definition helper_budget G W : derives G (Le (helper_storage W) (ArithmeticTermTowerBounds.iterate helper_height W)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (helper_storage (Var 0)) G (fun _=>W) W (fun _=>reflexive G W)) as H.
 rewrite helper_storage_subst in H;exact H.
Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (Imp (model (Var 12) (Var 11) (Var 10) (Var 9) (Succ (Var 12))) (Imp (model (Var 8) (Var 7) (Var 6) (Var 5) (Succ (Var 8))) (Imp (Le (limit (Var 4)) (Var 8)) (Imp (Le (Var 2) (Var 4)) (Imp (Le (Var 1) (Var 4)) (Imp (fact (Var 9) (Succ (Var 12)) EnvShift [(Var 3);(Var 2)]) (Imp (fact (Var 9) (Succ (Var 12)) EnvGet [(Var 3);(Var 1);(Var 0)]) (certificate (Var 4) (Var 11) (Var 10) (Var 8) (Var 5) (Var 2) (Var 1) (Var 0)))))))))))))))))))))).
Proof. do 13 apply all_intro;do 7 apply imp_intro;eapply construct;[apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition fixed_universal : derives [] (All (All (All (All (All (All (All (All (All (Imp (model (Var 8) (Var 7) (Var 6) (Var 5) (Succ (Var 8))) (Imp (Le (limit (Var 4)) (Var 8)) (Imp (Le (Var 2) (Var 4)) (Imp (Le (Var 1) (Var 4)) (Imp (fact (Var 5) (Succ (Var 8)) EnvShift [(Var 3);(Var 2)]) (Imp (fact (Var 5) (Succ (Var 8)) EnvGet [(Var 3);(Var 1);(Var 0)]) (certificate (Var 4) (Var 7) (Var 6) (Var 8) (Var 5) (Var 2) (Var 1) (Var 0))))))))))))))))).
Proof. do 9 apply all_intro;do 6 apply imp_intro;eapply fixed;[apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition lifted_universal : derives [] (All (All (All (All (All (All (All (All (All (Imp (model (Var 8) (Var 7) (Var 6) (Var 5) (Succ (Var 8))) (Imp (Le (limit (Var 4)) (Var 8)) (Imp (Le (lifted (Var 2)) (Var 4)) (Imp (Le (Succ (Var 1)) (Var 4)) (Imp (fact (Var 5) (Succ (Var 8)) EnvShift [(Var 3);(Var 2)]) (Imp (fact (Var 5) (Succ (Var 8)) EnvGet [(Var 3);(Var 1);(Var 0)]) (certificate (Var 4) (Var 7) (Var 6) (Var 8) (Var 5) (lifted (Var 2)) (Succ (Var 1)) (Var 0))))))))))))))))).
Proof. do 9 apply all_intro;do 6 apply imp_intro;eapply lifted_lookup;[apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition fresh_universal : derives [] (All (All (All (All (All (All (Imp (model (Var 5) (Var 4) (Var 3) (Var 2) (Succ (Var 5))) (Imp (Le (limit (Var 1)) (Var 5)) (Imp (Le (lifted (Var 0)) (Var 1)) (fact (Var 2) (Succ (Var 5)) EnvGet [lifted (Var 0);Zero;unary TVar (nc 0)])))))))))).
Proof. do 6 apply all_intro;do 3 apply imp_intro;eapply fresh_lookup;[apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticFixedLookupShift.
Print Assumptions ArithmeticFixedLookupShift.construct.
Print Assumptions ArithmeticFixedLookupShift.fixed.
Print Assumptions ArithmeticFixedLookupShift.lifted_lookup.
Print Assumptions ArithmeticFixedLookupShift.fresh_lookup.
Print Assumptions ArithmeticFixedLookupShift.helper_budget.
Print Assumptions ArithmeticFixedLookupShift.universal.
Print Assumptions ArithmeticFixedLookupShift.fixed_universal.
Print Assumptions ArithmeticFixedLookupShift.lifted_universal.
Print Assumptions ArithmeticFixedLookupShift.fresh_universal.
