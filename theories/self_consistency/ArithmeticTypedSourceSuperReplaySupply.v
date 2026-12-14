(** The little superdevelopment graph can be selected inside EA or enlarged
    into an arbitrary common graph whose carriers cover the local calls. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticDomainSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFiniteSetActions ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax
 ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticTypedSourceSuperReplay ArithmeticTypedSourceSuperReplayData ArithmeticParallelPassBounds ArithmeticParallelPassBudget
 ArithmeticParallelPassData ArithmeticParallelPassExistence ArithmeticParallelPassModels ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticFiniteComprehension ArithmeticPrefixRules ArithmeticFiniteSets.
Module ArithmeticTypedSourceSuperReplaySupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Abbreviation extends:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation loc:=ArithmeticTypedSourceSuperReplayData.local.
Local Abbreviation val:=ArithmeticTypedSourceSuperReplayData.value.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation original:=ArithmeticCheckerFacts.model.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition graph G w p X (Y:derives G (ready w p))
 (use:forall K f Z,extends G K f->derives K (loc (rename_term f w) (acted f p) Z)->derives K (rename_formula f X)):derives G X.
Proof.
 pose proof (renaming _ _ Datatypes.S Y) as yy;rewrite ready_rename in yy.
 eapply ex_elim;[exact (ArithmeticSuperdevelopment.exists_model G (runs w) (p 1) (Succ (raw w)))|].
 eapply (use _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|apply and_intro;[apply under;exact yy|]].
 unfold shift_term in *;rewrite <-runs_rename,<-raw_rename;eapply and_right;apply here.
Defined.
Definition fresh G w X (use:forall K f p Z,extends G K f->derives K (loc (rename_term f w) p Z)->derives K (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticParallelPassModels.all_tables G w);intros K g p m h r.
 apply (graph K (rename_term g w) p);[exact r|];intros J k Z m1 l;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use J (fun j=>k (g j)) (acted k p) Z);[intros A H;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (m1 _ (m _ H))|].
 rewrite <-ArithmeticEquality.rename_term_comp;exact l.
Defined.
Definition receive G V C R Q w p Z B S n t u (MR:derives G (original C R (Succ C))) (M:derives G (super V R (Succ C) Q))
 (L:derives G (loc w p Z)) (MS:derives G (original B S (Succ B))) (X:derives G (Le (Add n t) w))
 (SC:derives G (fact S (Succ B) Scope [n;t])) (E:derives G (reach V Q n t u)):derives G (val w p Z n t u).
Proof. eapply ArithmeticTypedSourceSuperReplay.replay;[exact MR|exact M|exact L|apply and_intro;[exact X|eapply ArithmeticParallelPassExistence.scoped;[exact MS|get L|exact X|exact SC]]|exact E]. Defined.
Theorem size G V C R Q B S w n t u (MR:derives G (original C R (Succ C))) (M:derives G (super V R (Succ C) Q))
 (MS:derives G (original B S (Succ B))) (X:derives G (Le (Add n t) w)) (SC:derives G (fact S (Succ B) Scope [n;t]))
 (E:derives G (reach V Q n t u)):derives G (Le (Add n u) (it 26 w)).
Proof.
 apply (fresh G w);intros K f p Z mv L;cbn [rename_formula rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename.
 pose proof (mv _ MR) as mr;rewrite model_rename in mr.
 pose proof (mv _ M) as mm;rewrite ArithmeticSuperdevelopment.model_rename in mm.
 pose proof (mv _ MS) as ms;rewrite model_rename in ms.
 pose proof (mv _ SC) as sc;rewrite fact_rename in sc;cbn [map rename_term] in sc.
 pose proof (mv _ E) as e;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in e.
 pose proof (mv _ X) as x;cbn [rename_formula rename_term] in x.
 pose proof (receive K _ _ _ _ _ p Z _ _ _ _ _ mr mm L ms x sc e) as one.
 eapply ArithmeticParallelPassBudget.sweep_price;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact x]|get one].
Qed.
Definition embed G V W B C R S Q Z n t u (X:derives G (Le V W)) (K:derives G (Le B C))
 (MB:derives G (original B R (Succ B))) (MC:derives G (original C S (Succ C))) (P:derives G (super V R (Succ B) Q)) (L:derives G (super W S (Succ C) Z))
 (F:derives G (reach V Q n t u)):derives G (reach W Z n t u).
Proof. apply and_intro;[eapply transitive;[eapply and_left;exact F|apply ArithmeticSuccessorDeductions.successor_monotone;exact X]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[eapply (ArithmeticRelativeModelCarrier.included_models G ArithmeticSuperdevelopment.rules);[exact X|apply ArithmeticSuccessorDeductions.successor_monotone;exact K|eapply ArithmeticModelCarrier.original_included;[exact K|exact MB|exact MC]|exact P|exact L]|eapply and_left;exact F|eapply and_right;exact F].
Defined.
Theorem restrict G V C R Q W A S Z B F w n t u (MR:derives G (original C R (Succ C))) (M:derives G (super V R (Succ C) Q))
 (MS:derives G (original A S (Succ A))) (N:derives G (super W S (Succ A) Z)) (stage:derives G (Le (runs w) W)) (base:derives G (Le (raw w) A))
 (MB:derives G (original B F (Succ B))) (X:derives G (Le (Add n t) w)) (SC:derives G (fact F (Succ B) Scope [n;t])) (E:derives G (reach V Q n t u)):
 derives G (reach W Z n t u).
Proof.
 apply (fresh G w);intros K g p D m l;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename.
 pose proof (m _ MR) as mr;rewrite model_rename in mr.
 pose proof (m _ M) as mm;rewrite ArithmeticSuperdevelopment.model_rename in mm.
 pose proof (m _ MS) as ms;rewrite model_rename in ms.
 pose proof (m _ N) as nn;rewrite ArithmeticSuperdevelopment.model_rename in nn.
 pose proof (m _ MB) as mb;rewrite model_rename in mb.
 pose proof (m _ stage) as st;cbn [rename_formula] in st;rewrite runs_rename in st.
 pose proof (m _ base) as bs;cbn [rename_formula] in bs;rewrite raw_rename in bs.
 pose proof (m _ SC) as sc;rewrite fact_rename in sc;cbn [map rename_term] in sc.
 pose proof (m _ E) as e;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in e.
 pose proof (m _ X) as x;cbn [rename_formula rename_term] in x.
 pose proof (receive K _ _ _ _ _ p D _ _ _ _ _ mr mm l mb x sc e) as data.
 pose proof (and_left _ _ _ l) as rd.
 eapply embed;[exact st|exact bs|get rd|exact ms|eapply and_right;exact l|exact nn|eapply and_left;exact data].
Qed.
End ArithmeticTypedSourceSuperReplaySupply.
Print Assumptions ArithmeticTypedSourceSuperReplaySupply.size.
Print Assumptions ArithmeticTypedSourceSuperReplaySupply.restrict.
