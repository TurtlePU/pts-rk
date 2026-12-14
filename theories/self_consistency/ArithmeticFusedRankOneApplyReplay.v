(** Replay any observed application of normalized operands at rank one.
    The actual finite worker clause chooses the neutral or contracted head.
    Both the target carrier and the output budget depend only on the operands
    and their scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticWorkerBodyRankOneOrigin ArithmeticFusedRankOneResetReplay ArithmeticJointApplicationBounds ArithmeticFusedZeroSelection
 ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticWorkerBodyZeroProjection ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticFusedRankOneApplyReplay.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition head w:=query Apply [Succ Zero;w;w;w;ArithmeticJointApplicationBounds.node w].
Definition output w:=Add (ArithmeticJointApplicationBounds.node w) (ArithmeticFusedRankOneResetReplay.value w).
Definition app P n f u v:=ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) Apply [Succ Zero;n;f;u;v].
Definition data S N w n f u v:=And (conditions S) (And (conditions N)
 (And (Le (syntax_bound N) (syntax_bound S)) (And (Le (worker_bound N) (worker_bound S))
 (And (ArithmeticFusedRankOneResetReplay.room N w) (And (Le (head w) (worker_bound N)) (And (Le n w)
 (And (Le f w) (And (Le u w) (And (ArithmeticHereditaryNormalSyntax.normal S n f)
 (And (ArithmeticHereditaryNormalSyntax.normal S n u) (app S n f u v))))))))))).
Definition result N w n f u v:=And (Le v (output w)) (app N n f u v).
Lemma head_ren w g:rename_term g (head w)=head (rename_term g w).
Proof. unfold head,query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite ArithmeticJointApplicationBounds.node_rename;reflexivity. Qed.
Lemma app_ren P n f u v g:rename_formula g (app P n f u v)=app (rename_parameters g P) (rename_term g n) (rename_term g f) (rename_term g u) (rename_term g v).
Proof. unfold app;rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma data_ren S N w n f u v g:rename_formula g (data S N w n f u v)=data (rename_parameters g S) (rename_parameters g N)
 (rename_term g w) (rename_term g n) (rename_term g f) (rename_term g u) (rename_term g v).
Proof. unfold data,ArithmeticFusedRankOneResetReplay.room;cbn [rename_formula];rewrite !conditions_rename,ArithmeticFusedRankOneResetReplay.cost_ren,
 head_ren,!ArithmeticHereditaryNormalSyntax.normal_rename,app_ren;reflexivity. Qed.
Lemma result_ren N w n f u v g:rename_formula g (result N w n f u v)=result (rename_parameters g N)
 (rename_term g w) (rename_term g n) (rename_term g f) (rename_term g u) (rename_term g v).
Proof. unfold result,output;cbn [rename_formula rename_term];rewrite ArithmeticJointApplicationBounds.node_rename,ArithmeticFusedRankOneResetReplay.value_ren,app_ren;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition neutral G S N w n f u v x (H:derives G (data S N w n f u v)) (XF:derives G (Eq x f)) (XV:derives G (Eq (binary TApp x u) v))
 (build:derives G (conditions N)->derives G (Le (query Apply [Succ Zero;n;x;u;binary TApp x u]) (worker_bound N))->derives G (app N n x u (binary TApp x u))):
 derives G (result N w n f u v).
Proof.
 assert (XB:derives G (Le x w)) by (eapply left_equality;[apply symmetry;exact XF|get H]).
 assert (UB:derives G (Le u w)) by (get H). assert (NB:derives G (Le n w)) by (get H).
 pose proof (ArithmeticJointApplicationBounds.node_bound G w x u XB UB) as B.
 apply and_intro.
 - eapply left_equality;[exact XV|eapply transitive;[exact B|apply ArithmeticAdditionCancellation.extend_right]].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [Succ Zero;n;x;u;binary TApp x u]);[split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact XF|split;[apply eq_reflexivity|split;[exact XV|exact tt]]]]]|].
   apply build;[get H|]. eapply transitive with (t:=head w);[|get H].
   unfold head,query,invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition beta G S N w n f u v ann t (H:derives G (data S N w n f u v)) (EF:derives G (Eq (binary TLam ann t) f))
 (SF:derives G (ArithmeticHereditaryFacts.fact (worker_table S) (Succ (worker_bound S)) SubstituteForm [Zero;Zero;n;t;u;v])):
 derives G (result N w n f u v).
Proof.
 assert (MS:derives G (conditions S)) by (get H). assert (AP:derives G (app S n f u v)) by (get H).
 pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped G S n f MS
 (ArithmeticJointApplicationBounds.worker_field G S Apply [Succ Zero;n;f;u;v] 1 AP)
 (ArithmeticJointApplicationBounds.worker_field G S Apply [Succ Zero;n;f;u;v] 2 AP) ltac:(get H)) as SC.
 assert (LC:derives G (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [n;binary TLam ann t])).
 { eapply ArithmeticFactTransport.transport;[|exact SC];split;[apply eq_reflexivity|split;[apply symmetry;exact EF|exact tt]]. }
 pose proof (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ n ann t (original_model _ _ MS) LC) as TT.
 assert (BF:derives G (Le (binary TLam ann t) w)) by (eapply left_equality;[apply symmetry;exact EF|get H]).
 assert (BT:derives G (Le t w)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact BF]).
 assert (IQ:derives G (ArithmeticFusedRankOneResetReplay.input S N w n t u v)) by
 (repeat first [exact BT|exact SF|exact (and_right _ _ _ TT)|get H|apply and_intro]).
 pose proof (ArithmeticFusedRankOneResetReplay.substitute _ _ _ _ _ _ _ _ IQ) as VX.
 apply and_intro;[eapply transitive;[eapply and_left;exact VX|apply ArithmeticDigitBounds.extend_left]|].
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticFusedRankOneResetReplay.beta _ S N w n ann t u v IQ BF)].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EF|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]].
Defined.
Local Ltac fields ctx S N w n f u v H h cl args EF EU EV HX :=
 let PH:=fresh "pdata" in pose proof (push h (worker_bound S) ctx _ H) as PH;unfold raise in PH;rewrite data_ren in PH;
 unfold branch,raise;rewrite result_ren;
 ArithmeticWorkerBodyZeroProjection.argument_at cl Apply args [Succ Zero;n;f;u;v] 2 EF;
 ArithmeticWorkerBodyZeroProjection.argument_at cl Apply args [Succ Zero;n;f;u;v] 3 EU;
 ArithmeticWorkerBodyZeroProjection.argument_at cl Apply args [Succ Zero;n;f;u;v] 4 EV;
 match goal with |-derives (?F::?C) _=>pose proof (under C F _ PH) as HX end.
Local Ltac plain ctx S N w n f u v H h cl x y ctor :=
 let EF:=fresh "EF" in let EU:=fresh "EU" in let EV:=fresh "EV" in let HX:=fresh "HX" in
 let args:=constr:([Var 0;Var 1;x;y;binary TApp x y]) in fields ctx S N w n f u v H h cl args EF EU EV HX;
 eapply (neutral _ (up_parameters h S) (up_parameters h N) _ _ _ _ _ x);[exact HX|exact EF|
 eapply transitivity;[eapply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry;exact EU]|exact EV]|
 let MM:=fresh in let HH:=fresh in intros MM HH;eapply ctor;[exact (worker_model _ _ MM)|exact HH]].
Definition recover G S N w n f u v (H:derives G (data S N w n f u v)):derives G (result N w n f u v).
Proof.
 eapply (ArithmeticHereditaryFacts.cases _ Apply (worker_bound S) (syntax_table S) (Succ (syntax_bound S)) (worker_table S) (Succ (worker_bound S)) [Succ Zero;n;f;u;v]);[|apply worker_model;get H|get H].
 split;[plain G S N w n f u v H 4 (apply_leaf TSort) (unary TSort (Var 2)) (Var 3) ArithmeticHereditaryConstructors.apply_sort|].
 split;[plain G S N w n f u v H 4 (apply_leaf TVar) (unary TVar (Var 2)) (Var 3) ArithmeticHereditaryConstructors.apply_variable|].
 split;[plain G S N w n f u v H 5 (apply_node TPi) (binary TPi (Var 2) (Var 3)) (Var 4) ArithmeticHereditaryConstructors.apply_product|].
 split;[plain G S N w n f u v H 5 (apply_node TApp) (binary TApp (Var 2) (Var 3)) (Var 4) ArithmeticHereditaryConstructors.apply_application|].
 split;[|exact tt].
 let args:=constr:([Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5]) in
 fields G S N w n f u v H 6 apply_beta args EF EU EV HX;
 ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [Succ Zero;n;f;u;v] 0 ER;
 ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [Succ Zero;n;f;u;v] 1 EN.
 ArithmeticWorkerBodyZeroProjection.recursive_at apply_beta 0 SubstituteForm [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] SX.
 eapply (beta _ (up_parameters 6 S) (up_parameters 6 N) _ _ _ _ _ (Var 2) (Var 3));[exact HX|exact EF|].
 eapply ArithmeticFactTransport.transport;[|exact SX]. split;[eapply imp_elim;[apply arithmetic,successor_injective|exact ER]|].
 split;[apply eq_reflexivity|split;[exact EN|split;[apply eq_reflexivity|split;[exact EU|split;[exact EV|exact tt]]]]].
Defined.
End ArithmeticFusedRankOneApplyReplay.
Print Assumptions ArithmeticFusedRankOneApplyReplay.recover.
