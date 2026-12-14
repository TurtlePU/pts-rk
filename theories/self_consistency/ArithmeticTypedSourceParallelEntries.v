(** Both actual source substitutions start as redexes in one shared sweep
    graph. Their domain, body, codomain, argument and depth are read from
    the accepted normalized child data. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticTreeCodes ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticGroundHornSyntax ArithmeticTermTowerBounds ArithmeticTreeDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceBinderPackets
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticTypedSourceImageApplication
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceImages ArithmeticNormalViews ArithmeticReadbackNodeCases
 ArithmeticScopeConstructors ArithmeticAuxiliaryScope ArithmeticParallelPassBounds ArithmeticParallelPassModels ArithmeticParallelPassExistence
 ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep ArithmeticParallelRoundResources ArithmeticParallelRounds ArithmeticParallelTypedSpines ArithmeticTowerRowSyntax
 ArithmeticWorkerBodyParallelRoot ArithmeticTypedSourceProductTyping ArithmeticTypedSourceBetaDispatch ArithmeticSourceEqualityPackets ArithmeticSourceBetaChildren
 ArithmeticSourceBinderDomain ArithmeticSourceBinderTrip ArithmeticSourceBetaWindow ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceApplicationReserve
 ArithmeticNormalizedProgram ArithmeticBoundedDigits ArithmeticTypedSourceWorkerSelection ArithmeticSourcePacketWindow ArithmeticRelativeHornCases ArithmeticContextInsertionSyntax ArithmeticTowerSyntax ArithmeticDigitSubstitution ArithmeticTowerFixedIteration ArithmeticBoundedDigitSubstitution ArithmeticFusedZeroHead ArithmeticWorkerTransportNeutral ArithmeticAdditionOrder ArithmeticSourceBinderLayout.
Module ArithmeticTypedSourceParallelEntries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Abbreviation setup:=ArithmeticParallelRoundStep.setup.
Local Abbreviation trace:=ArithmeticParallelRoundSyntax.trace.
Local Abbreviation slots:=ArithmeticParallelPassExistence.slots.
Local Abbreviation space:=ArithmeticParallelPassExistence.space.
Local Abbreviation fs:=(nat->term).
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition parts P n ann t C x:=And (normal P n ann) (And (normal P (Succ n) t) (And (normal P (Succ n) C) (normal P n x))).
Lemma parts_rename P n a t C x f:rename_formula f (parts P n a t C x)=parts (rename_parameters f P) (rename_term f n) (rename_term f a) (rename_term f t) (rename_term f C) (rename_term f x).
Proof. unfold parts;cbn [rename_formula];rewrite !normal_rename;reflexivity. Qed.
Definition roots h M b T n p a t C x r:=And (trace (setup h M b T n p) (root a t x) r) (trace (setup h M b T n p) (root a C x) r).
Definition stored h M b T n a t C x r p:=And (ready M p) (roots h M b T n p a t C x r).
Definition certificate h M b T n a t C x r:=ArithmeticBoundedQuantifierBlocks.exists_block 7 (space 7 M)
 (stored (up 7 h) (up 7 M) (up 7 b) (up 7 T) (up 7 n) (up 7 a) (up 7 t) (up 7 C) (up 7 x) (up 7 r) (slots (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6))).
Lemma root_subst a t x f:subst_term f (root a t x)=root (subst_term f a) (subst_term f t) (subst_term f x).
Proof. unfold root;rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma stored_subst h M b T n a t C x r u v w y z k l f:subst_formula f (stored h M b T n a t C x r (slots u v w y z k l))=
 stored (subst_term f h) (subst_term f M) (subst_term f b) (subst_term f T) (subst_term f n) (subst_term f a) (subst_term f t) (subst_term f C) (subst_term f x) (subst_term f r)
 (slots (subst_term f u) (subst_term f v) (subst_term f w) (subst_term f y) (subst_term f z) (subst_term f k) (subst_term f l)).
Proof. unfold stored,roots;cbn [rename_formula subst_formula];rewrite ArithmeticParallelPassExistence.ready_subst,!ArithmeticParallelRoundSyntax.trace_subst,!root_subst;reflexivity. Qed.
Lemma stored_rename h M b T n a t C x r u v w y z k l f:rename_formula f (stored h M b T n a t C x r (slots u v w y z k l))=
 stored (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f n) (rename_term f a) (rename_term f t) (rename_term f C) (rename_term f x) (rename_term f r)
 (slots (rename_term f u) (rename_term f v) (rename_term f w) (rename_term f y) (rename_term f z) (rename_term f k) (rename_term f l)).
Proof. unfold stored,roots;cbn [rename_formula];rewrite ArithmeticParallelPassBounds.ready_rename,!ArithmeticParallelRoundSyntax.trace_rename,!ArithmeticWorkerBodyParallelRoot.root_rename;reflexivity. Qed.
Lemma certificate_rename h M b T n a t C x r f:rename_formula f (certificate h M b T n a t C x r)=
 certificate (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) (rename_term f n) (rename_term f a) (rename_term f t) (rename_term f C) (rename_term f x) (rename_term f r).
Proof. unfold certificate;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticParallelPassExistence.space_rename,stored_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G h M b T n a t C x r p (H:forall i,i<7->derives G (Le (p i) (ArithmeticParallelPassModels.bound i M))) (P:derives G (ready M p))
 (Y:derives G (roots h M b T n p a t C x r)):derives G (certificate h M b T n a t C x r).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses G 7 _ _ p);[intros i I;eapply transitive;[apply H;exact I|apply ArithmeticParallelPassExistence.room;exact I]|].
 rewrite stored_subst,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Defined.
Definition field G P n t i (H:derives G (normal P n t)):derives G (Le (nth i [n;t] Zero) (normal_bound P)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G (normal_table P) (Succ (normal_bound P)) Lookup [n;t] i H). Defined.
Definition root_price G n a t x W (N:derives G (Le n W)) (A:derives G (Le a W)) (T:derives G (Le t W)) (X:derives G (Le x W)):
 derives G (Le (Add n (root a t x)) (iterate 128 W)).
Proof.
 pose (f:=fun i=>nth i [n;a;t;x] Zero).
 pose proof (expression_bound (Add (Var 0) (root (Var 1) (Var 2) (Var 3))) G f W ltac:(intros [|[|[|[|i]]]];first [assumption|apply zero|destruct i;apply zero])) as B.
 cbn [subst_term] in B;rewrite root_subst in B;eapply transitive;[exact B|apply height_monotone;vm_compute;lia].
Defined.
Definition scope_charge G P M p n t (K:derives G (conditions P)) (Y:derives G (ready M p)) (S:derives G (Le (syntax_bound P) M))
 (N:derives G (Le n M)) (B:derives G (Le t M)) (F:derives G (normal P n t)):
 derives G (fact (p 2) (Succ (scopes M)) Scope [n;t]).
Proof.
 eapply (ArithmeticAuxiliaryScope.normal_scope G true (normal_bound P) (syntax_bound P) (scopes M) (syntax_table P) (normal_table P) (p 2));[|exact (original_model _ _ K)|get Y|exact (normal_model _ _ K)|exact F|].
 - eapply transitive;[exact S|];eapply transitive;[apply source_region|exact (ArithmeticCallBounds.call_field G Scope [region M;region M] 0)].
 - apply scope_room;eapply transitive;[exact N|apply source_region|exact B|apply source_region].
Defined.
Definition single G h M b T n j w r p P a t x
 (Y:derives G (ready M p)) (F:derives G (ArithmeticTowerSyntax.segment h M b T))
 (L:derives G (Le (ArithmeticParallelRoundResources.last j r) h)) (D:derives G (ArithmeticBoundedDigits.digitF T b j w))
 (M0:derives G (conditions P)) (S:derives G (Le (syntax_bound P) M))
 (BM:derives G (Le (normal_bound P) M)) (B:derives G (Le (Add n (root a t x)) w))
 (NA:derives G (normal P n a)) (NT:derives G (normal P (Succ n) t)) (NX:derives G (normal P n x)):
 derives G (trace (setup h M b T n p) (root a t x) r).
Proof.
 assert (J:derives G (Le j h)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L]).
 assert (W:derives G (Le w M)) by (eapply and_left;eapply ArithmeticTowerRowSyntax.node_value;[eapply ArithmeticTowerRowSyntax.segment_node;[exact F|exact J]|exact D]).
 assert (ROOT:derives G (Le (root a t x) (region M))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact B|eapply transitive;[exact W|apply source_region]]]).
 assert (NL:derives G (Le n (region M))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact B|eapply transitive;[exact W|apply source_region]]]).
 eapply (ArithmeticParallelRounds.run G h M b T n p r j w);[exact Y|exact F|].
 apply and_intro;[exact L|apply and_intro;[exact D|apply and_intro;[exact B|]]].
 eapply (ArithmeticScopeConstructors.node G AppNode);[get Y| | |apply scope_room;assumption].
 - eapply (ArithmeticScopeConstructors.node G LamNode);[get Y| | |apply scope_room;[exact NL|eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact ROOT]]].
   + eapply scope_charge;[exact M0|exact Y|exact S|eapply transitive;[exact (field G P n a 0 NA)|exact BM]|eapply transitive;[exact (field G P n a 1 NA)|exact BM]|exact NA].
   + eapply scope_charge;[exact M0|exact Y|exact S|eapply transitive;[exact (field G P (Succ n) t 0 NT)|exact BM]|eapply transitive;[exact (field G P (Succ n) t 1 NT)|exact BM]|exact NT].
 - eapply scope_charge;[exact M0|exact Y|exact S|eapply transitive;[exact (field G P n x 0 NX)|exact BM]|eapply transitive;[exact (field G P n x 1 NX)|exact BM]|exact NX].
Defined.
Definition choose G h M b T n j w r P a t C x
 (F:derives G (ArithmeticTowerSyntax.segment h M b T))
 (L:derives G (Le (ArithmeticParallelRoundResources.last j r) h)) (D:derives G (ArithmeticBoundedDigits.digitF T b j w))
 (M0:derives G (conditions P)) (S0:derives G (Le (syntax_bound P) M)) (BM:derives G (Le (normal_bound P) M))
 (B1:derives G (Le (Add n (root a t x)) w)) (B2:derives G (Le (Add n (root a C x)) w))
 (N:derives G (parts P n a t C x)):derives G (certificate h M b T n a t C x r).
Proof.
 apply (ArithmeticParallelPassModels.all_tables G M);intros J f p m B Y;rewrite certificate_rename.
 pose proof (m _ F) as F1;rewrite ArithmeticTowerRowSyntax.segment_rename in F1.
 pose proof (m _ D) as D1;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in D1.
 pose proof (m _ L) as L1;unfold ArithmeticParallelRoundResources.last in L1;cbn [rename_formula rename_term] in L1.
 pose proof (m _ M0) as M1;rewrite conditions_rename in M1.
 pose proof (m _ B1) as U;cbn [rename_formula rename_term] in U;rewrite ArithmeticWorkerBodyParallelRoot.root_rename in U.
 pose proof (m _ B2) as V;cbn [rename_formula rename_term] in V;rewrite ArithmeticWorkerBodyParallelRoot.root_rename in V.
 pose proof (m _ N) as NF;rewrite parts_rename in NF.
 eapply pack;[exact B|exact Y|unfold roots;apply and_intro];(eapply single;[exact Y|exact F1|exact L1|exact D1|exact M1|exact (m _ S0)|exact (m _ BM)|first [exact U|exact V]|get NF|get NF|get NF]).
Defined.
Definition histories (e:fs) n a t C x r:=certificate (e 3) (e 4) (e 5) (e 6) n a t C x r.
Definition staged G (e:fs) mid stop n a t C x r (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid))
 (WIN:derives G (ArithmeticTypedSourceParallelFunding.window e mid stop 384 r))
 (N:derives G (parts (at_model mid) n a t C x)):derives G (histories e n a t C x r).
Proof.
 pose (w:=iterate 384 (digit mid));pose (j:=ArithmeticTowerFixedIteration.advance 384 (index mid)).
 pose proof (and_right _ _ _ WIN) as P;pose proof (and_right _ _ _ P) as DIG.
 assert (L:derives G (Le (ArithmeticParallelRoundResources.last j r) (e 3))).
 { eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;apply ArithmeticSourceBinderLayout.ordered|eapply and_left;exact P]. }
 assert (J:derives G (Le j (e 3))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact L]).
 assert (W:derives G (Le w (e 4))) by (exact (ArithmeticSourceStageConstruction.upper G e j w SG J DIG)).
 pose proof (ArithmeticSourceModelWitnesses.carriers G (seed mid) (digit mid) (and_right _ _ _ (and_right _ _ _ F))) as C0.
 assert (PRE:derives G (Le (iterate 256 (digit mid)) (e 4))) by (eapply transitive;[apply (height_monotone 256 384);lia|exact W]).
 pose (P0:=at_model mid).
 assert (MS:derives G (conditions P0)) by (exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ F)))))).
 assert (na:derives G (normal P0 n a)) by (get N).
 assert (nt:derives G (normal P0 (Succ n) t)) by (get N).
 assert (nc:derives G (normal P0 (Succ n) C)) by (get N).
 assert (nx:derives G (normal P0 n x)) by (get N).
 pose proof (and_right _ _ _ C0) as CAR.
 eapply (choose G (e 3) (e 4) (e 5) (e 6) n j w r P0);[exact SG|exact L|exact DIG|exact MS|eapply transitive;[eapply and_left;exact C0|exact PRE]|eapply transitive;[exact CAR|exact PRE]| | |exact N].
 all:eapply (root_price G n _ _ _ (iterate 256 (digit mid))).
 all:eapply transitive;[first [exact (field G P0 n a 0 na)|exact (field G P0 n a 1 na)|exact (field G P0 (Succ n) t 1 nt)|exact (field G P0 (Succ n) C 1 nc)|exact (field G P0 n x 1 nx)]|exact CAR].
Defined.
Definition annotation (q:option ArithmeticWorkerTransportNeutral.kind) (w:fs):=match q with None=>w 0|Some _=>w 10 end.
Definition subject (q:option ArithmeticWorkerTransportNeutral.kind) (w:fs):=match q with None=>w 1|Some _=>w 11 end.
Definition selected G P (p w:fs) q (M:derives G (conditions P)) (D:derives G (ArithmeticTypedSourceApplicationCases.data P p q w)):
 derives G (parts P (p 0) (annotation q w) (subject q w) (w 11) (w 2)).
Proof.
 pose proof (and_left _ _ _ D) as CH.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ CH)))) as GR.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ CH)))) as AX.
 pose proof (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ AX) as NX.
 assert (NC:derives G (normal P (Succ (p 0)) (w 11))) by (get GR).
 destruct q as [h|];unfold parts,annotation,subject;apply and_intro.
 - get GR.
 - apply and_intro;[exact NC|apply and_intro;assumption].
 - pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ CH))) as FF.
   exact (and_left _ _ _ (ArithmeticFusedZeroHead.children G P LamNode (p 0) (w 0) (w 1) M (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ FF))).
 - pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ CH))) as FF.
   apply and_intro;[exact (and_right _ _ _ (ArithmeticFusedZeroHead.children G P LamNode (p 0) (w 0) (w 1) M (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ FF)))|apply and_intro;assumption].
Defined.
Theorem application G b (e:fs) mid stop r d z C (p w:fs) mode
 (E:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) r))
 (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (L:derives G (Le (Add (index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (index stop)))
 (D:derives G (ArithmeticTypedSourceApplicationCases.data (at_model mid) p mode w))
 (H:derives G (ArithmeticTypedSourceGradeCertificate.grade (at_model mid) (p 0) (p 1) (ArithmeticTypedSourceBinderPackets.pi (p 6) (p 7)) d)):
 derives G (histories e (p 0) (annotation mode w) (subject mode w) (w 11) (w 2) (Succ (w 15))).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ F))))) as M.
 eapply staged;[exact SG|exact F|eapply ArithmeticTypedSourceParallelFunding.application_data;[lia|exact E|exact SG|exact F|exact O|exact L|exact M|exact D|exact H]|eapply selected;[exact M|exact D]].
Qed.
Theorem beta G (e:fs) a b c r d u v w (p wa wc wt wx:fs) (T:ArithmeticSourceBinderTrip.trip G e a b d u v w)
 (O:derives G (ArithmeticSourceBetaWindow.origin e a b c r d p)) (B:derives G (ArithmeticSourceBinderDomain.basis false e a d p))
 (HA:derives G (ArithmeticTypedSourceBetaDispatch.domain (at_model w) (ArithmeticSourceBetaChildren.params p) wa))
 (HC:derives G (ArithmeticTypedSourceBetaDispatch.cod (at_model w) (ArithmeticSourceBetaChildren.params p) wa wc))
 (HT:derives G (ArithmeticTypedSourceBetaDispatch.body (at_model w) (ArithmeticSourceBetaChildren.params p) wa wt))
 (HX:derives G (ArithmeticTypedSourceBetaDispatch.argument (at_model w) (ArithmeticSourceBetaChildren.params p) wx)):
 derives G (histories e (p 2) (wa 7) (wt 7) (wc 7) (wx 7) (Succ (p 12))).
Proof.
 eapply staged;[exact (ArithmeticSourceBinderTrip.segment T)|exact (ArithmeticSourceBinderTrip.body_paid T)|eapply ArithmeticTypedSourceParallelFunding.beta;[lia|exact T|exact O|exact B]|].
 unfold parts;apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;first [exact HA|exact HT|exact HC|exact HX].
Qed.
End ArithmeticTypedSourceParallelEntries.
Print Assumptions ArithmeticTypedSourceParallelEntries.application.
Print Assumptions ArithmeticTypedSourceParallelEntries.beta.
