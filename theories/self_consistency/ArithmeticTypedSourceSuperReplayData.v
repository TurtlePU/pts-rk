(** Quantitative local replay data for one optional superdevelopment.  The
    separate superdevelopment table can accept several results at one input. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallArguments ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticParallelPassInduction ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassNodes ArithmeticParallelPassBudget ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodySortSeed ArithmeticWorkerBodySortSupport ArithmeticRawExponentBudget
 ArithmeticNumericEnvelopes ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticBoundedTermNodes
 ArithmeticTermNodesBounds ArithmeticTermNodesProgram ArithmeticTermNodesRecovery ArithmeticTermNodesTotality ArithmeticTermNodesSyntax
 ArithmeticDigitSubstitution ArithmeticShiftNodesSyntax ArithmeticDiscreteOrder ArithmeticScopeConstructors ArithmeticScopeViews ArithmeticNormalConstructors
 ArithmeticTermTowerBounds ArithmeticContextInsertionSyntax ArithmeticStructuralCallBounds ArithmeticTreeDeductions ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticTypedSourceSuperReplayData.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticParallelPassData.ArithmeticParallelPassData ArithmeticParallelPassNodes.ArithmeticParallelPassNodes.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation ceiling:=ArithmeticWorkerBodyRankOneResult.ceiling.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation fs:=(nat->term).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition input w (p:fs) n t:=And (Le (Add n t) w) (scope w p n t).
Definition value w (p:fs) Z n t v:=And (reach (runs w) Z n t v)
 (And (Le v (code w)) (And (scope w p n v) (And (support w p v) (count w p (weight w t) v)))).
Definition property w (p:fs) Z n t v:=Imp (input w p n t) (value w p Z n t v).
Definition local w (p:fs) Z:=And (ready w p) (super (runs w) (p 1) (Succ (raw w)) Z).
Lemma local_rename w p Z f:rename_formula f (local w p Z)=local (rename_term f w) (acted f p) (rename_term f Z).
Proof. unfold local;cbn [rename_formula];rewrite ready_rename,ArithmeticSuperdevelopment.model_rename;cbn [rename_term];rewrite runs_rename,raw_rename;reflexivity. Qed.
Lemma input_rename w p n t f:rename_formula f (input w p n t)=input (rename_term f w) (acted f p) (rename_term f n) (rename_term f t).
Proof. unfold input;cbn [rename_formula rename_term];rewrite scope_rename;reflexivity. Qed.
Lemma value_rename w p Z n t v f:rename_formula f (value w p Z n t v)=value (rename_term f w) (acted f p) (rename_term f Z) (rename_term f n) (rename_term f t) (rename_term f v).
Proof. unfold value;cbn [rename_formula];rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,runs_rename,ArithmeticWorkerBodyRankOneResult.code_rename,scope_rename,support_rename,count_rename;reflexivity. Qed.
Lemma prop_rename w p Z n t v f:rename_formula f (property w p Z n t v)=property (rename_term f w) (acted f p) (rename_term f Z) (rename_term f n) (rename_term f t) (rename_term f v).
Proof. unfold property;cbn [rename_formula];rewrite input_rename,value_rename;reflexivity. Qed.
Lemma prop_subst w p Z n t v f:subst_formula f (property w p Z n t v)=property (subst_term f w) (fun i=>subst_term f (p i)) (subst_term f Z) (subst_term f n) (subst_term f t) (subst_term f v).
Proof. unfold property,input,value;cbn [subst_formula subst_term];rewrite ArithmeticWorkerBodyParallelProgram.pass_subst,runs_subst,ArithmeticWorkerBodyRankOneResult.code_subst,!scope_subst,support_subst,count_subst;reflexivity. Qed.
Lemma prop_ext' w p q Z n t u (E:forall i,p i=q i):property w p Z n t u=property w q Z n t u.
Proof. unfold property,input,value,scope,support,count;rewrite !E;reflexivity. Qed.
Lemma prop_bounded w p Z n t v:bounded (property w p Z n t v).
Proof. unfold property,input,value,scope,support,count,reach;repeat first [apply bounded_imp|apply bounded_and|apply fact_bounded|apply ArithmeticWorkerBodySortSupport.fact_bounded|apply ArithmeticBoundedTermNodes.entry_bounded|constructor]. Qed.
Definition finish G w p Z n t v (M:derives G (ready w p)) (N:derives G (Le n w)) (T:derives G (Le t w))
 (R:derives G (reach (runs w) Z n t v)) (S:derives G (scope w p n v)) (L:derives G (support w p v))
 (C:derives G (count w p (weight w t) v)):derives G (value w p Z n t v).
Proof. unfold value;apply and_intro;[exact R|apply and_intro;[exact (limit G w p n t v M N T S L C)|apply and_intro;[exact S|apply and_intro;assumption]]]. Defined.
Definition cap_room G w:derives G (Le (ceiling w) (region w)).
Proof.
 eapply transitive;[|apply output_region];unfold code.
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply transitive;[|apply ArithmeticRawExponentBudget.weight_lower];unfold ArithmeticRawExponentBudget.weight.
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower];eapply transitive;[|apply ArithmeticNumericEnvelopes.ambient_lower].
 eapply transitive;apply ArithmeticAdditionCancellation.extend_right.
Defined.
Definition self_weight G w t:derives G (Le t (weight w t)).
Proof. unfold weight,ArithmeticWorkerBodyRankOneWeight.weight;eapply transitive;[apply ArithmeticDigitBounds.product_lower,ArithmeticRawExponentBudget.successor_positive|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. Defined.
Definition count_from G w p C Q n t (MP:derives G (ready w p)) (MQ:derives G (ArithmeticTermNodesProgram.model C Q))
 (L:derives G (Le (ArithmeticTermNodesBounds.limit (scopes w)) C)) (X:derives G (input w p n t)):derives G (count w p (weight w t) t).
Proof.
 pose proof (ArithmeticTermNodesTotality.total G (scopes w) (p 2) C Q n t ltac:(get MP) MQ L (and_right _ _ _ X)) as A.
 pose proof (renaming _ _ Datatypes.S MP) as mm;rewrite ready_rename in mm.
 pose proof (renaming _ _ Datatypes.S MQ) as qq;rewrite ArithmeticTermNodesProgram.model_rename in qq.
 pose proof (renaming _ _ Datatypes.S (and_left _ _ _ X)) as xx;cbn [rename_formula rename_term] in xx.
 eapply ex_elim;[exact A|];unfold shift_formula;rewrite count_rename.
 match goal with |-derives (?F::?K) _=>pose proof (here K F) as v0 end.
 match goal with |-derives ?K _=>assert (B:derives K (Le (shift_term t) (shift_term w))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply under;exact xx]) end.
 eapply ArithmeticBoundedTermNodes.introduce;[eapply transitive;[eapply and_left;exact v0|apply self_weight]|].
 eapply ArithmeticTermNodesRecovery.recover;[apply under;exact qq|apply under;get mm|do 2 eapply and_right;exact v0|].
 apply node_room;[apply ArithmeticParallelPassNodes.n_room;exact B|eapply transitive;[eapply and_left;exact v0|eapply transitive;[apply self_weight|apply weight_mass;exact B]]].
Defined.
Definition identity G w p Z n t (P:derives G (local w p Z)) (X:derives G (input w p n t)):derives G (value w p Z n t t).
Proof.
 pose proof (and_left _ _ _ P) as M;pose proof (and_left _ _ _ X) as B.
 assert (N:derives G (Le n w)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]).
 assert (T:derives G (Le t w)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B]).
 eapply finish;[exact M|exact N|exact T| |eapply and_right;exact X| |].
 - eapply ArithmeticSuperdevelopment.refl;[eapply and_right;exact P|apply run_room;apply ArithmeticParallelPassNodes.n_room;assumption].
 - eapply (ArithmeticWorkerBodySortSeed.seed G (scopes w) (p 2) (sorts w) (p 6) (ceiling w) t n);[get M|get M|apply sort_room,cap_room|eapply transitive;[exact T|eapply transitive;[apply successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right]]|eapply and_right;exact X].
 - pose (C:=ArithmeticTermNodesBounds.limit (scopes w)).
   pose proof (renaming _ _ Datatypes.S M) as mm;rewrite ready_rename in mm.
   pose proof (renaming _ _ Datatypes.S X) as xx;rewrite input_rename in xx.
   eapply ex_elim;[exact (ArithmeticTermNodesProgram.exists_model G C)|];unfold shift_formula;rewrite count_rename.
   eapply count_from;[apply under;exact mm|eapply and_right;apply here|unfold C,shift_term;rewrite ArithmeticTermNodesBounds.limit_rename,scopes_rename;apply reflexive|apply under;exact xx].
Defined.
Definition node_inputs G w p q n a b (M:derives G (ready w p)) (X:derives G (input w p n (binary (tag q) a b))):
 derives G (And (input w p n a) (input w p (ArithmeticBinaryConstructors.next q n) b)).
Proof. pose proof (and_left _ _ _ X) as P;pose proof (ArithmeticScopeViews.node_children G q (scopes w) (p 2) n a b ltac:(get M) (and_right _ _ _ X)) as S.
 apply and_intro;apply and_intro;[eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,first_bound|exact P]|eapply and_left;exact S|eapply transitive;[apply ArithmeticParallelPassInduction.right_size|exact P]|eapply and_right;exact S].
Defined.
Definition join G w p Z q n a b A B (M:derives G (local w p Z)) (IN:derives G (input w p n (binary (tag q) a b)))
 (X:derives G (value w p Z n a A)) (Y:derives G (value w p Z (ArithmeticBinaryConstructors.next q n) b B)):
 derives G (value w p Z n (binary (tag q) a b) (binary (tag q) A B)).
Proof.
 pose proof (and_left _ _ _ M) as MP;pose proof (and_left _ _ _ IN) as IN0.
 assert (N:derives G (Le n w)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact IN0]).
 assert (T:derives G (Le (binary (tag q) a b) w)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact IN0]).
 assert (out:derives G (Le (binary (tag q) A B) (region w))) by (apply node_region;[get X|get Y]).
 eapply finish;[exact MP|exact N|exact T| |eapply (ArithmeticScopeConstructors.node _ q);[get MP|get X|get Y|apply scope_room;[apply n_room;exact N|exact out]]|
 eapply (ArithmeticWorkerBodySortSupport.node _ _ _ q);[get MP|get X|get Y|apply sort_room;exact out]|
 eapply binary_count;[exact MP|exact T|exact out|get X|get Y]].
 assert (room:derives G (Le (ArithmeticWorkerBodyParallelProgram.query n (binary (tag q) a b) (binary (tag q) A B)) (runs w))) by
 (apply run_room;[apply n_room;exact N|apply n_room;exact T|exact out]).
 destruct q;[eapply (ArithmeticSuperdevelopment.binder _ false)|eapply (ArithmeticSuperdevelopment.binder _ true)|eapply ArithmeticSuperdevelopment.application];
 [get M|get X|get Y|exact room|get M|get X|get Y|exact room|get M|get X|get Y|exact room].
Defined.
End ArithmeticTypedSourceSuperReplayData.
Print Assumptions ArithmeticTypedSourceSuperReplayData.identity.
Print Assumptions ArithmeticTypedSourceSuperReplayData.join.
