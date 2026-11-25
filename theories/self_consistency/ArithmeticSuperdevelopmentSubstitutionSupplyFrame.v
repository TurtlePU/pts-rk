(** The action frame uses one compact source graph for both operands and
    the ambient target graph for their weakened edges. Every frame guard
    follows from the three public supply bounds, with six auxiliary tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticSuperdevelopmentSubstitutionSupplyBudget ArithmeticSuperdevelopmentSubstitutionHeight ArithmeticTermNodesBounds ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortShift ArithmeticWorkerBodySortCodeSyntax ArithmeticWorkerBodyRankOneResult ArithmeticSuperdevelopment ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionArgumentAction ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticParallelPassBounds.
Module ArithmeticSuperdevelopmentSubstitutionSupplyFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSuperdevelopmentSubstitutionSupplyBudget.ArithmeticSuperdevelopmentSubstitutionSupplyBudget.
Local Abbreviation check:=ArithmeticCheckerFacts.model.
Local Abbreviation graph:=ArithmeticSuperdevelopment.model.
Local Abbreviation mass:=ArithmeticWorkerBodyRankOneResult.mass.
Local Abbreviation ceiling:=ArithmeticWorkerBodyRankOneResult.ceiling.
Definition nodes w A:=Add (ArithmeticTermNodesBounds.limit A) (ArithmeticTermNodesProgram.query (raw w) (mass w)).
Definition sorts w:=Add (ArithmeticWorkerBodySortSupport.query (ceiling w) (ceiling w)) (ArithmeticWorkerBodySortShift.query (raw w) (ceiling w)).
Lemma compact_rename w f: rename_term f (compact w)=compact (rename_term f w). Proof. apply iterate_rename. Qed.
Lemma scopes_rename w f: rename_term f (scopes w)=scopes (rename_term f w). Proof. unfold scopes,tier;rewrite iterate_rename,compact_rename;reflexivity. Qed.
Lemma raw_rename w f: rename_term f (raw w)=raw (rename_term f w). Proof. unfold raw,tier;rewrite iterate_rename,scopes_rename;reflexivity. Qed.
Lemma nodes_rename w A f:rename_term f (nodes w A)=nodes (rename_term f w) (rename_term f A).
Proof. unfold nodes,ArithmeticTermNodesProgram.query;cbn [rename_term];rewrite ArithmeticTermNodesBounds.limit_rename,ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite raw_rename,ArithmeticWorkerBodyRankOneResult.mass_rename;reflexivity. Qed.
Lemma sorts_rename w f:rename_term f (sorts w)=sorts (rename_term f w).
Proof. unfold sorts,ArithmeticWorkerBodySortShift.query,ArithmeticWorkerBodySortSupport.query;cbn [rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite raw_rename,ArithmeticWorkerBodyRankOneResult.ceiling_rename;reflexivity. Qed.
Definition table i w A (q:nat->term):=match i with
 |0=>check (compact w) (q 0) (Succ (compact w))
 |1=>graph (compact w) (q 0) (Succ (compact w)) (q 1)
 |2=>check (scopes w) (q 2) (Succ (scopes w))
 |3=>check (raw w) (q 3) (Succ (raw w))
 |4=>ArithmeticTermNodesProgram.model (nodes w A) (q 4)
 |5=>ArithmeticWorkerBodySortSupport.model (sorts w) (q 5)
 |_=>Eq Zero Zero end.
Definition slots w A T B R V D (q:nat->term) i:=match i with
 |0=>compact w|1=>q 1|2=>q 0|3=>Succ(compact w)|4=>A|5=>T|6=>raw w|7=>q 3|8=>B|9=>R|10=>V|11=>D|12=>compact w|13=>w|14=>nodes w A|15=>q 4|16=>sorts w|17=>q 5|18=>scopes w|19=>q 2|20=>V|21=>D|22=>B|23=>R|24=>compact w|25=>q 1|26=>compact w|27=>q 0|28=>scopes w|_=>q 2 end.
Local Opaque iterate.
Definition compact_raw G w:derives G (Le (compact w) (raw w)).
Proof. eapply transitive;[apply larger|apply larger]. Defined.
Definition compact_room G w:derives G (Le (compact w) (room w)).
Proof. eapply transitive;[apply compact_raw|apply larger]. Defined.
Definition seed_raw G w:derives G (Le w (raw w)).
Proof. eapply transitive;[apply larger|apply compact_raw]. Defined.
Definition frame G w A T B R V D q
 (S0:derives G (check A T (Succ A))) (Raw:derives G (check B R (Succ B))) (Super:derives G (graph V R (Succ B) D))
 (sa:derives G (Le (room w) A)) (sb:derives G (Le (room w) B)) (sv:derives G (Le (room w) V))
 (M:forall i,i<6->derives G (table i w A q)):
 ArithmeticSuperdevelopmentSubstitutionActionModels.settings G (slots w A T B R V D q).
Proof.
 pose proof (M 0 ltac:(lia)) as orig;pose proof (M 1 ltac:(lia)) as super;pose proof (M 2 ltac:(lia)) as aux;pose proof (M 3 ltac:(lia)) as raw0;pose proof (M 4 ltac:(lia)) as count;pose proof (M 5 ltac:(lia)) as support.
 constructor.
 - constructor.
   + constructor;cbn [slots].
     * apply and_intro;[exact S0|apply and_intro;assumption].
     * exact raw0.
     * eapply transitive;[apply positive_scope|exact sa].
     * apply ArithmeticAdditionCancellation.extend_right.
     * apply ArithmeticDigitBounds.extend_left.
     * apply ArithmeticAdditionCancellation.extend_right.
     * apply ArithmeticDigitBounds.extend_left.
   + constructor;cbn [ArithmeticSuperdevelopmentSubstitutionArgumentAction.shadow slots].
     * reflexivity.
     * exact super.
     * exact orig.
     * exact aux.
     * exact raw0.
     * exact Raw.
     * exact Super.
     * apply scope_room.
     * eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.shift|apply raise;lia].
     * eapply transitive;[apply shifted_raw|exact sb].
     * eapply transitive;[apply room_query|exact sv].
     * apply compact_raw.
     * apply compact_raw.
     * apply larger.
   + apply replay;lia.
   + apply replay;lia.
   + apply weakening_scopes.
 - reflexivity.
 - exact super.
 - exact orig.
 - exact Raw.
 - exact Super.
 - exact aux.
 - eapply transitive;[apply scope_room|eapply transitive;[eapply transitive;[apply larger|apply larger]|exact sa]].
 - apply seed_raw.
 - apply compact_raw.
 - apply small_scopes.
 - eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.raw|apply raise;lia].
 - apply larger.
 - eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.interchange|eapply transitive;[apply raise;lia|exact sb]].
 - eapply transitive;[apply plain_query|exact sv].
 - eapply transitive;[apply replay;lia|eapply transitive;[apply compact_room|exact sv]].
 - eapply transitive;[apply replay;lia|eapply transitive;[apply compact_room|exact sb]].
Defined.
Definition entry_bounds G w V B (v:derives G (Le (room w) V)) (b:derives G (Le (room w) B)):
 derives G (And (Le (ArithmeticParallelPassBounds.runs w) (compact w)) (And (Le (ArithmeticParallelPassBounds.raw w) (compact w))
 (And (Le (ArithmeticParallelPassBounds.runs w) V) (Le (ArithmeticParallelPassBounds.raw w) B)))).
Proof. apply and_intro;[apply replay_input|apply and_intro;[apply raw_input|apply and_intro]];eapply transitive;[apply replay_input|eapply transitive;[apply compact_room|exact v]|apply raw_input|eapply transitive;[apply compact_room|exact b]]. Defined.
End ArithmeticSuperdevelopmentSubstitutionSupplyFrame.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionSupplyFrame.frame.
