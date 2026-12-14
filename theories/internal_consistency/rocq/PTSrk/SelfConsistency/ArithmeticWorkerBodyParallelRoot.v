(** The first full parallel sweep of an actual typed functional reset.
    Both contracted terms have normal operands. The classifier sibling
    is recovered from the literal typing_lambda rule in the same table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingInversion
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroHead ArithmeticWorkerBodyRankOneOrigin ArithmeticCallBounds
 ArithmeticScopeModelRecovery ArithmeticRawSingleSubstitution ArithmeticExistingRawSubstitution ArithmeticSubstitutionModelRecovery
 ArithmeticTermTowerBounds ArithmeticWorkerBodyAtomicPrice ArithmeticWorkerBodyFunctionalRoom ArithmeticFusedZeroBinderPrice
 ArithmeticWorkerBodyParallelProgram ArithmeticContextInsertionSyntax ArithmeticStructuralCallBounds ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticDigitSubstitution ArithmeticWitnessAssignments
 ArithmeticOriginalModelExistence ArithmeticFiniteSetActions ArithmeticWorkerBodyRankOneResult ArithmeticNormalViews
 ArithmeticReadbackNodeCases ArithmeticCallSyntax.
Module ArithmeticWorkerBodyParallelRoot.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram ArithmeticFusedZeroBinderPrice.ArithmeticFusedZeroBinderPrice.
Import ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Local Ltac select H:=ArithmeticWorkerBodyRankOneResult.select_from H.
Local Abbreviation normop:=ArithmeticNormalizedProgram.Normal.
Local Abbreviation typop:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation nf:=ArithmeticNormalizedFacts.fact.
Local Abbreviation qry:=ArithmeticNormalizedProgram.query.

Definition codomain G P n D Ann t A C (M:derives G (conditions P))
 (TF:derives G (typing P n D (binary TLam Ann t) (binary TPi A C))):derives G (normal P (Succ n) C).
Proof.
 eapply run;[|exact (ArithmeticTypingInversion.typing_invert G TLam _ _ _ _ _ n D _ (binary TPi A C) (normal_model _ _ M) TF)].
 split;[|exact tt]. unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise,normal.
 rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term].
 match goal with |-derives ?X _=>
 let tc:=constr:(ArithmeticNormalizedProgram.typing_lambda) in
 let args:=constr:([Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TPi (Var 4) (Var 5)]) in
 let actual:=constr:([n;D;binary TLam Ann t;binary TPi A C]) in
 pose proof (argument X tc (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
  (ArithmeticNormalizedProgram.slot typop) args actual 0 eq_refl (here _ _)) as K;
 pose proof (argument X tc (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
  (ArithmeticNormalizedProgram.slot typop) args actual 3 eq_refl (here _ _)) as B;
 pose proof (recursive_premise X tc (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
  (qry typop actual) 4 (ArithmeticNormalizedProgram.slot normop) [Succ (Var 0);Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F
 end.
 cbn [nth] in K,B;unfold up in B;rewrite binary_rename in B.
 eapply ArithmeticFactTransport.transport;[|exact F];split;[apply successor;exact K|split;[eapply ArithmeticBinaryConstructors.binary_second;exact B|exact tt]].
Defined.

Definition raw_bound w:=iterate 164 w.
Definition pass_bound w:=iterate 274 w.
Definition root Ann t u:=binary TApp (binary TLam Ann t) u.
Lemma root_rename Ann t u f:rename_term f (root Ann t u)=root (rename_term f Ann) (rename_term f t) (rename_term f u).
Proof. unfold root;rewrite !binary_rename;reflexivity. Qed.
Lemma root_subst Ann t u f:subst_term f (root Ann t u)=root (subst_term f Ann) (subst_term f t) (subst_term f u).
Proof. unfold root;rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Definition data G w x (B:derives G (Le x w)):derives G (Le x (raw_bound w)).
Proof. eapply transitive;[exact B|apply increasing]. Defined.
Definition depth G n w (B:derives G (Le n w)):derives G (Le (Succ n) (raw_bound w)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact B|].
 eapply transitive;[apply ArithmeticExponentLaws.lower|apply (height_monotone 1 164);lia]. Defined.
Definition redex G w Ann t u (A:derives G (Le Ann w)) (B:derives G (Le t w)) (U:derives G (Le u w)):
 derives G (Le (root Ann t u) (raw_bound w)).
Proof.
 eapply transitive with (t:=root w w w).
 - unfold root,binary;repeat first [exact A|exact B|exact U|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
 - eapply transitive with (t:=iterate (height (root (Var 0) (Var 0) (Var 0))) w).
   + apply (ArithmeticFusedZeroBinderPrice.one (fun z=>root z z z) _ (fun z f=>root_subst z z z f) eq_refl),reflexive.
   + unfold raw_bound;apply height_monotone;vm_compute;lia.
Defined.

Definition head G w n t v (N:derives G (Le n (raw_bound w))) (T:derives G (Le t (raw_bound w)))
 (V:derives G (Le v (raw_bound w))):derives G (Le (query n t v) (pass_bound w)).
Proof.
 unfold query,pass_bound;change (derives G (Le (invoke Context [n;t;v]) (iterate (110+164) w)));rewrite iterate_add.
 apply (ArithmeticWorkerBodyFunctionalRoom.head G (raw_bound w));[cbn;lia|].
 intros [|[|[|i]]] I;cbn in *;try assumption;lia.
Defined.
Definition small_scope G P w R n t (M:derives G (conditions P)) (MR:derives G (ArithmeticCheckerFacts.model (raw_bound w) R (Succ (raw_bound w))))
 (S:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;t]))
 (N:derives G (Le n (Succ w))) (B:derives G (Le t (Succ w))):derives G (fact R (Succ (raw_bound w)) Scope [n;t]).
Proof.
 eapply ArithmeticScopeModelRecovery.from_fields with (A:=Succ w);[exact (original_model _ _ M)|exact MR| |exact S|exact N|exact B].
 change (derives G (Le (ArithmeticSubstitutionModelRecovery.syntax_limit w) (iterate 164 w))).
 eapply transitive with (t:=iterate 70 w);[|apply height_monotone;lia].
 apply (one _ _ ArithmeticSubstitutionModelRecovery.syntax_limit_subst ArithmeticWorkerBodyAtomicPrice.syntax_height),reflexive.
Defined.
Definition result w R H n Ann t u:=BEx (raw_bound w) (And
 (fact (shift_term R) (Succ (raw_bound (shift_term w))) Substitute [Zero;shift_term u;shift_term t;Var 0])
 (pass (pass_bound (shift_term w)) (shift_term H) (shift_term n) (root (shift_term Ann) (shift_term t) (shift_term u)) (Var 0))).
Lemma result_rename w R H n Ann t u f:rename_formula f (result w R H n Ann t u)=result (rename_term f w) (rename_term f R)
 (rename_term f H) (rename_term f n) (rename_term f Ann) (rename_term f t) (rename_term f u).
Proof. unfold result,BEx,raw_bound,pass_bound;cbn [rename_formula rename_term];rewrite fact_rename,pass_rename,root_rename,!iterate_rename;
 cbn [map rename_term lift_rename];repeat first [rewrite iterate_rename|rewrite rename_shift];reflexivity. Qed.
Definition produce G w R H n Ann t u v (B:derives G (Le v (raw_bound w)))
 (F:derives G (fact R (Succ (raw_bound w)) Substitute [Zero;u;t;v]))
 (S:derives G (pass (pass_bound w) H n (root Ann t u) v)):derives G (result w R H n Ann t u).
Proof.
 apply (ex_intro _ _ v);cbn [inst subst_formula];rewrite fact_subst,pass_subst,root_subst;
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 unfold raw_bound,pass_bound;rewrite !iterate_subst,!instantiate_shift_term.
 apply and_intro;[exact B|apply and_intro;assumption].
Defined.
Definition input P w n Ann t u:=And (conditions P) (And (Le (Succ w) (worker_bound P))
 (And (Le n w) (And (Le Ann w) (And (Le t w) (And (Le u w)
 (And (normal P n Ann) (And (normal P (Succ n) t) (normal P n u)))))))).
Lemma input_rename P w n Ann t u f:rename_formula f (input P w n Ann t u)=input (rename_parameters f P) (rename_term f w)
 (rename_term f n) (rename_term f Ann) (rename_term f t) (rename_term f u).
Proof. unfold input;cbn [rename_formula rename_term];rewrite conditions_rename,!normal_rename;reflexivity. Qed.
Definition pass_model P w R H:=ArithmeticWorkerBodyParallelProgram.model (pass_bound w) R (Succ (raw_bound w)) (normal_table P) (Succ (normal_bound P)) H.
Lemma pass_model_rename P w R H f:rename_formula f (pass_model P w R H)=pass_model (rename_parameters f P) (rename_term f w) (rename_term f R) (rename_term f H).
Proof. unfold pass_model,raw_bound,pass_bound;rewrite ArithmeticWorkerBodyParallelProgram.model_rename;cbn [rename_term];rewrite !iterate_rename;reflexivity. Qed.
Definition terminal G P w n Ann t u R H v (I:derives G (input P w n Ann t u)) (MH:derives G (pass_model P w R H))
 (SF:derives G (fact R (Succ (raw_bound w)) Substitute [Zero;u;t;v])):derives G (result w R H n Ann t u).
Proof.
 unfold input in I.
 assert (NW:derives G (Le n w)) by (select I).
 assert (AW:derives G (Le Ann w)) by (select I).
 assert (TW:derives G (Le t w)) by (select I).
 assert (UW:derives G (Le u w)) by (select I).
 pose proof (data _ _ _ NW) as Nd;pose proof (depth _ _ _ NW) as sd.
 pose proof (data _ _ _ AW) as Ad;pose proof (data _ _ _ TW) as Td;pose proof (data _ _ _ UW) as Ud.
 pose proof (redex _ _ _ _ _ AW TW UW) as Rh.
 assert (La:derives G (Le (binary TLam Ann t) (raw_bound w))) by
 (eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact Rh]).
 assert (V:derives G (Le v (raw_bound w))) by (apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Substitute [Zero;u;t;v] 3 SF)).
 eapply (produce _ _ _ _ _ _ _ _ v);[exact V|exact SF|].
 eapply (ArithmeticWorkerBodyParallelProgram.beta G (pass_bound w) R (Succ (raw_bound w)) (normal_table P) (Succ (normal_bound P)) H n
 (binary TLam Ann t) u Ann t u v);[exact MH| | |exact SF|apply head;assumption].
 - eapply (binder _ true);[exact MH| | |apply head;assumption].
   + eapply fixed;[exact MH|select I|apply head;assumption].
   + eapply fixed;[exact MH|select I|apply head;assumption].
 - eapply fixed;[exact MH|select I|apply head;assumption].
Defined.
Definition first_pass G P w n Ann t u R H (I:derives G (input P w n Ann t u))
 (MR:derives G (ArithmeticCheckerFacts.model (raw_bound w) R (Succ (raw_bound w)))) (MH:derives G (pass_model P w R H)):
 derives G (result w R H n Ann t u).
Proof.
 assert (M:derives G (conditions P)) by (unfold input in I;select I).
 assert (Sw:derives G (Le (Succ w) (worker_bound P))) by (unfold input in I;select I).
 assert (N:derives G (Le n w)) by (unfold input in I;select I).
 assert (T:derives G (Le t w)) by (unfold input in I;select I).
 assert (U:derives G (Le u w)) by (unfold input in I;select I).
 assert (sc_t:derives G (fact R (Succ (raw_bound w)) Scope [Succ n;t])).
 { apply (small_scope G P w R);[exact M|exact MR| |apply ArithmeticSuccessorDeductions.successor_monotone;exact N|apply successor_right;exact T].
   apply (ArithmeticWorkerBodyRankOneOrigin.scoped _ P);[exact M|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact N|exact Sw]|
    eapply transitive;[apply successor_right;exact T|exact Sw]|unfold input in I;select I]. }
 assert (sc_u:derives G (fact R (Succ (raw_bound w)) Scope [n;u])).
 { apply (small_scope G P w R);[exact M|exact MR| |apply successor_right;exact N|apply successor_right;exact U].
   apply (ArithmeticWorkerBodyRankOneOrigin.scoped _ P);[exact M|eapply transitive;[apply successor_right;exact N|exact Sw]|
    eapply transitive;[apply successor_right;exact U|exact Sw]|unfold input in I;select I]. }
 pose proof (ArithmeticRawSingleSubstitution.original_exists G (raw_bound w) R w n u t MR
   (ArithmeticWorkerBodyAtomicPrice.original G w) sc_t sc_u N T U) as X.
 pose proof (renaming _ _ Datatypes.S I) as PI;rewrite input_rename in PI.
 pose proof (renaming _ _ Datatypes.S MH) as PM;rewrite pass_model_rename in PM.
 unfold ArithmeticExistingRawSubstitution.result,raw_bound,shift_term in X;rewrite !iterate_rename in X.
 eapply ex_elim;[exact X|]. unfold shift_formula;rewrite result_rename.
 eapply terminal;[apply under;exact PI|apply under;exact PM|eapply and_right;apply here].
Defined.

Definition inputs P w n D Ann t A C u:=And (conditions P) (And (Le (Succ w) (worker_bound P))
 (And (Le n w) (And (Le (binary TLam Ann t) w) (And (Le (binary TPi A C) w) (And (Le u w)
 (And (typing P n D (binary TLam Ann t) (binary TPi A C)) (And (normal P n (binary TLam Ann t)) (normal P n u)))))))).
Lemma inputs_rename P w n D Ann t A C u f:rename_formula f (inputs P w n D Ann t A C u)=
 inputs (rename_parameters f P) (rename_term f w) (rename_term f n) (rename_term f D) (rename_term f Ann) (rename_term f t)
 (rename_term f A) (rename_term f C) (rename_term f u).
Proof. unfold inputs;cbn [rename_formula rename_term];rewrite conditions_rename,typing_rename,!normal_rename,!binary_rename;reflexivity. Qed.
Definition pair w R H n Ann t C u:=And (result w R H n Ann t u) (result w R H n Ann C u).
Lemma pair_rename w R H n Ann t C u f:rename_formula f (pair w R H n Ann t C u)=pair (rename_term f w) (rename_term f R)
 (rename_term f H) (rename_term f n) (rename_term f Ann) (rename_term f t) (rename_term f C) (rename_term f u).
Proof. unfold pair;cbn [rename_formula];rewrite !result_rename;reflexivity. Qed.
Definition joint G P w n D Ann t A C u R H (I:derives G (inputs P w n D Ann t A C u))
 (MR:derives G (ArithmeticCheckerFacts.model (raw_bound w) R (Succ (raw_bound w)))) (MH:derives G (pass_model P w R H)):
 derives G (pair w R H n Ann t C u).
Proof.
 unfold inputs in I;assert (M:derives G (conditions P)) by (select I).
 pose proof (ArithmeticFusedZeroHead.children G P LamNode n Ann t M ltac:(select I)) as kids.
 pose proof (codomain G P n D Ann t A C M ltac:(select I)) as cn.
 assert (F:derives G (Le (binary TLam Ann t) w)) by (select I).
 assert (T:derives G (Le (binary TPi A C) w)) by (select I).
 assert (an:derives G (Le Ann w)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact F]).
 assert (bt:derives G (Le t w)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact F]).
 assert (bc:derives G (Le C w)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact T]).
 unfold pair;apply and_intro; (eapply (first_pass _ P);[|exact MR|exact MH]);
 unfold input;repeat first [assumption|select kids|select I|apply and_intro].
Defined.

(** A single pass table and a single compact syntax table serve both roots.
    The existence proof uses fresh least tables chosen from the input digit. *)
Definition ready P w R n Ann t C u:=BEx (capacity (Succ (pass_bound w))) (And
 (pass_model (rename_parameters S P) (shift_term w) (shift_term R) (Var 0))
 (pair (shift_term w) (shift_term R) (Var 0) (shift_term n) (shift_term Ann) (shift_term t) (shift_term C) (shift_term u))).
Definition package P w n Ann t C u:=BEx (capacity (Succ (raw_bound w))) (And
 (ArithmeticCheckerFacts.model (raw_bound (shift_term w)) (Var 0) (Succ (raw_bound (shift_term w))))
 (ready (rename_parameters S P) (shift_term w) (Var 0) (shift_term n) (shift_term Ann) (shift_term t) (shift_term C) (shift_term u))).
Definition with_original G P w n D Ann t A C u R (I:derives G (inputs P w n D Ann t A C u))
 (MR:derives G (ArithmeticCheckerFacts.model (raw_bound w) R (Succ (raw_bound w)))) : derives G (ready P w R n Ann t C u).
Proof.
 pose proof (renaming _ _ Datatypes.S I) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR;
 unfold raw_bound in PR;cbn [rename_term] in PR;rewrite iterate_rename in PR.
 pose proof (ArithmeticWorkerBodyParallelProgram.exists_model G (pass_bound w) R (Succ (raw_bound w)) (normal_table P) (Succ (normal_bound P))) as X.
 unfold BEx,shift_term,capacity,pass_bound,raw_bound in X;cbn [rename_term] in X;rewrite !iterate_rename in X.
 unfold ready;eapply ex_elim;[exact X|]. apply fresh_exists;apply and_intro;[eapply and_left;apply here|].
 apply and_intro;[eapply and_right;apply here|].
 eapply joint;[apply under;exact PI|apply under;exact PR|eapply and_right;apply here].
Defined.
Definition chosen G P w n D Ann t A C u (I:derives G (inputs P w n D Ann t A C u)):derives G (package P w n Ann t C u).
Proof.
 pose proof (renaming _ _ Datatypes.S I) as PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (raw_bound w) (Succ (raw_bound w))) as X.
 unfold BEx,shift_term,capacity,raw_bound in X;cbn [rename_term] in X;rewrite !iterate_rename in X.
 unfold package;eapply ex_elim;[exact X|]. apply fresh_exists;apply and_intro;[eapply and_left;apply here|].
 apply and_intro;[eapply and_right;apply here|].
 eapply with_original;[apply under;exact PI|eapply and_right;apply here].
Defined.
End ArithmeticWorkerBodyParallelRoot.
Print Assumptions ArithmeticWorkerBodyParallelRoot.codomain.
Print Assumptions ArithmeticWorkerBodyParallelRoot.first_pass.
Print Assumptions ArithmeticWorkerBodyParallelRoot.joint.
Print Assumptions ArithmeticWorkerBodyParallelRoot.chosen.
