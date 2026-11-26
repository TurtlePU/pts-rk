(** No query-transport premise remains for a copied operand, at any
    offset or binder depth. This rule uses the shifted operand's two
    physical rank rows and the least raw and offset checkers only. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticOffsetShiftProgram ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup
 ArithmeticRankedCompactRows ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers ArithmeticUniformRankedNodes
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyCanonicalBinders ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedObservedNode ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyShiftEndpoint
 ArithmeticFusedOccurrenceCopyShiftPrices ArithmeticFusedOccurrenceCopyShiftLayer ArithmeticFusedOccurrenceCopyShiftSelected ArithmeticFusedOccurrenceCopyShiftReconstruction
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyShiftClosure.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation obs:=ArithmeticUniformStampObservers.models.
Local Abbreviation rm:=ArithmeticCheckerFacts.model. Local Abbreviation om:=ArithmeticOffsetShiftProgram.model. Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation qstar:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation shape0:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyShiftPrices.tables. Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyShiftLayer.location.
Local Abbreviation route:=ArithmeticFusedOccurrenceCopyShiftLayer.route. Local Abbreviation fields:=ArithmeticFusedOccurrenceCopyShiftSelected.fields.
Local Abbreviation routes:=ArithmeticFusedOccurrenceCopyShiftLayer.routes. Local Abbreviation cond:=ArithmeticOffsetSubstitutionSetup.conditions.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in get r].
Theorem forward G Q p W R O Y U n t l i j k a m u d g h cap fg fh
 (M:derives G(obs p))(N:derives G(rm W R(Succ W)))(C:derives G(om O Y(Succ O)U(Succ O)))(Y0:derives G(rm O Y(Succ O)))
 (L:derives G(off U(Succ O)k a t u))(src:derives G(entry(pars p)cap n t l fg fh))(D:derives G(entry(pars p)d m u l g h))(sc:derives G(raw R(Succ W)Scope[m;u]))
 (depth:derives G(Eq m(Add n a)))(room:derives G(Le k n))(q:derives G(key(qstar Q)true p n t l i j)):derives G(key(qstar Q)true p m u l i j).
Proof.
 pose(old:=fun r=>ArithmeticRankedCompactRows.field G(pars p)cap n t l fg fh r src);pose(new:=fun r=>ArithmeticRankedCompactRows.field G(pars p)d m u l g h r D).
 assert (a0:derives G(Le a(rank p)))by(eapply transitive;[|exact(new 1)];eapply right_equality;[apply symmetry;exact depth|apply ArithmeticDigitBounds.extend_left]).
 eapply or_elim;[exact(classical G(shape0 true u))| |].
 - eapply ArithmeticFusedOccurrenceCopyShiftEndpoint.answer;[apply under;get M|apply under;exact N|apply under;exact C|apply under;exact L|apply under;exact src|apply under;exact D|apply under;exact sc|apply here|apply under;exact q].
 - apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply ArithmeticFusedOccurrenceCopyShiftQuery.enter,under|apply here].
   pose(s:=fun r=>nth r[n;t;l;m;u;k;a]Zero);eapply (ArithmeticFusedOccurrenceCopyQuerySpan.step G Q p i j s).
   + intros r b;do 7(destruct r as [|r];[first[exact(old 1)|exact(old 2)|exact(old 3)|exact(new 1)|exact(new 2)|eapply transitive;[exact room|exact(old 1)]|exact a0]|]);lia.
   + exact depth.
   + eapply ArithmeticFusedOccurrenceCopyOffsetEdge.observed;[exact M|exact src|exact Y0|exact C|exact a0|exact room|exact L].
   + exact room.
   + exact(ArithmeticDevelopedObservedNode.at_entry G p d m u l g h D).
   + eapply ArithmeticFusedOccurrenceCopyShiftQuery.extract;[exact(old 1)|exact(old 2)|exact(old 3)|exact q].
Qed.
Definition local G Q p a b v s n f x cap fg fh xg xh k (M:derives G(obs p))(T:derives G(tables p a))(O:derives G(rm(a 2)(a 3)(Succ(a 2))))
 (H:loc G(qstar Q)p a b v s n f x cap fg fh xg xh k):route G(qstar Q)p b v s n f x xg.
Proof.
 destruct b,v;[exact(ArithmeticFusedOccurrenceCopyCanonicalBinders.shifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ T H)|exact tt| |].
 all:destruct H as [root kids old left right depth room sh sr sc];pose(scopes:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode(a 0)(a 1)(s 1)(s 2)(s 3)ltac:(get T)sc);
 apply imp_intro;eapply forward;[apply under;exact M|apply under;get T|apply under;get T|apply under;exact O|apply under;exact sh|apply under;exact left|apply under;exact(fst kids)|apply under;eapply and_left;exact scopes|apply under;exact depth|apply under;exact room|apply here].
Defined.
Lemma obs_ext p q(E:forall i,p i=q i):obs p=obs q.
Proof. unfold obs,ArithmeticUniformStampObservers.ceiling_size,ArithmeticUniformStampObservers.guard_size,rank;repeat rewrite E;reflexivity. Qed.
Theorem at_offset G Q p P k (M:derives G(obs p))(C:derives G(cond P)):routes G(qstar Q)p(fields P k).
Proof.
 pose(coh:=ArithmeticOffsetSubstitutionSetup.coherence_conditions G P C).
 pose(w:=ArithmeticOffsetSubstitutionSetup.raw_source_model G P C);pose(y:=ArithmeticOffsetShiftCoherenceSetup.original_model G _ coh);pose(u:=ArithmeticOffsetShiftCoherenceSetup.offset_model G _ coh).
 intros K f p' a' mv ep ea b v s n fn x cap fg fh xg xh cut H.
 pose proof(mv _ M)as m;rewrite ArithmeticUniformStampObservers.models_ren in m;rewrite(obs_ext (ren f p) p' (fun i=>eq_sym(ep i))) in m.
 pose proof(mv _ w)as w0;rewrite ArithmeticCheckerFacts.model_rename in w0.
 pose proof(mv _ y)as y0;rewrite ArithmeticCheckerFacts.model_rename in y0.
 pose proof(mv _ u)as u0;rewrite ArithmeticOffsetShiftProgram.model_rename in u0.
 eapply local;[exact m|apply and_intro;[get m|apply and_intro;repeat rewrite ea;[exact w0|exact u0]]|repeat rewrite ea;exact y0|exact H].
Qed.
End ArithmeticFusedOccurrenceCopyShiftClosure.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftClosure.forward.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftClosure.at_offset.
