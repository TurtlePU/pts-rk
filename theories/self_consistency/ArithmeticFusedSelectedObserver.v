(** Fresh fixed observers for a selected classifier. Their grade ceiling
    depends only on the two source observers. The syntax carrier may also
    include the observer for the forthcoming greedy history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticRankedCompactRows ArithmeticRankedUniformObserver ArithmeticUniformStampObservers
 ArithmeticUniformStampSupply ArithmeticRankedSubstitutionSupply ArithmeticRankedSubstitutionSyntax ArithmeticUniformSweepInduction
 ArithmeticUniformContractumSupply ArithmeticUniformContractumRows ArithmeticGuardedContractumAmbient ArithmeticFusedSelectedWindow
 ArithmeticStampCopyGuardedSource ArithmeticStampCopyGuardedAllocation ArithmeticOffsetSubstitutionSetup ArithmeticSourceStageSelection
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation mod W R:=(ArithmeticCheckerFacts.model W R (Succ W)). Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source. Local Abbreviation rnP:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation orig:=ArithmeticStampCopyGuardedSource.origins. Local Abbreviation fixed:=ArithmeticUniformContractumRows.fixed.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Definition grades (s:fs):=Add (s 0)(s 22).
Definition width (s:fs) extra:=Add (s 0)(Add (s 7) extra).
Lemma width_rank G (p:fs):derives G (Le (p 1)(rank p)).
Proof.
 pose (u:=ArithmeticRankedUniformObserver.scalar (p 0)(p 1)(p 2)).
 eapply (transitive G (p 1) u);[apply successor_right;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|].
 exact (ArithmeticCallBounds.call_field G Context [u;u;u;u;u;u] 0).
Qed.
Record packet G (p s o:fs) extra C l h:=Packet {
 input_room:derives G (Le (s 0)(p 1)); observer_room:derives G (Le extra (p 1)); rounds:derives G (Le (s 9) (p 2));
 graphs:derives G (models p); in_scope:derives G (scope p (s 26)(s 36));
 raw_model:derives G (mod (s 13)(s 14));
 substitution:derives G (ArithmeticRankedSubstitutionSyntax.replaced s (s 34)(s 17)(s 30)(s 36));
 copied:derives G (cert s C l h); observed:derives G (fixed p s o l h)
}.
Definition source_room G p s o extra C l h (S:packet G p s o extra C l h):derives G(Le(s 0)(rank p)):=
 transitive G _ _ _ (input_room _ _ _ _ _ _ _ _ S)(width_rank G p).
Definition output G s o extra Z:=forall K f p C l h,mv G K f->packet K p (ren f s)(ren f o)(rn f extra) C l h->derives K (rename_formula f Z).
Definition carry G s o extra Z K f (m:mv G K f)(go:output G s o extra Z):output K (ren f s)(ren f o)(rn f extra)(rename_formula f Z).
Proof.
 intros J g p C l h g0 obj;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 destruct obj as [source room paid M S raw sub CP F];eapply (go J (fun j=>g(f j)) p C l h (ArithmeticSourceStageSelection.compose _ _ _ _ _ m g0));constructor.
 - unfold ren in source|-*;rewrite !rename_term_comp in source;exact source.
 - rewrite rename_term_comp in room;exact room.
 - unfold ren in paid|-*;rewrite ?rename_term_comp in paid;exact paid.
 - exact M.
 - unfold ren in S|-*;rewrite !rename_term_comp in S;exact S.
 - unfold ren in raw|-*;rewrite !rename_term_comp in raw;exact raw.
 - unfold ArithmeticRankedSubstitutionSyntax.replaced,ren in sub|-*;rewrite !rename_term_comp in sub;exact sub.
 - rewrite ArithmeticUniformContractumSupply.certified_comp in CP;exact CP.
 - unfold fixed in F|-*;apply and_intro.
   + pose proof (and_left _ _ _ F) as row;unfold ren in row|-*;rewrite !rename_term_comp in row;exact row.
   + pose proof (and_right _ _ _ F) as ambient.
     unfold ArithmeticGuardedContractumAmbient.all,ren in ambient|-*;rewrite !rename_term_comp in ambient.
     erewrite ArithmeticGuardedContractumAmbient.point_ext in ambient;[exact ambient| |];intro i;rewrite !rename_term_comp;reflexivity.
Defined.
Definition in_window G (s o:fs) P extra U top Z (src:fam G s P)(parents:derives G (orig s o))
 (same:s 35=s 26)(M:derives G (mod (width s extra) U))(paid:derives G (Le (s 9) top))(go:output G s o extra Z):derives G Z.
Proof.
 eapply (ArithmeticUniformStampSupply.allocate G (grades s)(width s extra) top U);[exact M|].
 intros J f Z1 C R E B Q H m observers.
 pose (a:=ren f s);pose (p:=ArithmeticUniformStampObservers.slots (rn f(grades s))(rn f(width s extra))(rn f top)(rn f U)Z1 C R E B Q H).
 pose (S:=ArithmeticRankedSubstitutionSupply.lift G s P J f m src).
 assert (sc:derives J (scope p (a 26)(a 36))).
 { pose proof (ArithmeticRankedSubstitutionSupply.destination _ _ _ S) as dest.
   change (derives J (ArithmeticCheckerFacts.fact (a 6)(Succ(a 7)) Scope [a 35;a 36])) in dest.
   unfold a,ren in dest;rewrite same in dest.
   eapply (ArithmeticModelCarrier.original_fact J (a 7)(rn f(width s extra))(a 6)(rn f U));[|exact (ArithmeticRankedSubstitutionSupply.scope_model _ _ _ S)| |exact dest].
   - cbn [width rn rename_term];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   - eapply and_left;exact observers. }
 eapply (ArithmeticFusedSelectedWindow.fresh J p a (ren f o) _ _ S).
 - pose proof (m _ parents) as O;rewrite ArithmeticStampCopyGuardedSource.origins_ren in O;exact O.
 - apply ArithmeticAdditionCancellation.extend_right.
 - apply ArithmeticDigitBounds.extend_left.
 - apply and_intro;[exact observers|apply and_intro;[exact (m _ paid)|apply and_intro;[unfold a,ren;rewrite same;apply eq_reflexivity|apply and_intro;[|exact sc]]]].
   eapply (transitive J _ (p 1));[apply ArithmeticAdditionCancellation.extend_right|apply width_rank].
 - intros K g cp l h mg cc mark.
   eapply (carry G s o extra Z J f m go K g (ren g p)cp l h mg);constructor.
   + change (derives K(Le(rn g(a 0))(rn g(p 1))));apply(mg (Le(a 0)(p 1)));apply ArithmeticAdditionCancellation.extend_right.
   + eapply transitive;apply ArithmeticDigitBounds.extend_left.
   + exact (mg _ (m _ paid)).
   + pose proof (mg _ observers) as u;rewrite ArithmeticUniformStampObservers.models_ren in u;exact u.
   + pose proof (mg _ sc) as u;unfold scope in u;rewrite ArithmeticCheckerFacts.fact_rename in u;exact u.
   + pose proof (mg _ (ArithmeticRankedSubstitutionSupply.raw_model _ _ _ S)) as u;rewrite ArithmeticCheckerFacts.model_rename in u;exact u.
   + pose proof (mg _ (ArithmeticRankedSubstitutionSupply.operation _ _ _ S)) as u;unfold ArithmeticRankedSubstitutionSyntax.replaced in u;rewrite ArithmeticCheckerFacts.fact_rename in u;exact u.
   + exact cc.
   + exact mark.
Qed.
Theorem allocate G s o P extra top Z (src:fam G s P)(parents:derives G (orig s o))
 (same:s 35=s 26)(paid:derives G (Le (s 9) top))(go:output G s o extra Z):derives G Z.
Proof.
 eapply (ArithmeticStampCopyGuardedAllocation.raw G (width s extra));intros J f U m bound MU.
 eapply (in_window J (ren f s)(ren f o)(rnP f P)(rn f extra) U (rn f top)(rename_formula f Z)).
 - exact (ArithmeticRankedSubstitutionSupply.lift G s P J f m src).
 - pose proof (m _ parents) as O;rewrite ArithmeticStampCopyGuardedSource.origins_ren in O;exact O.
 - unfold ren;rewrite same;reflexivity.
 - exact MU.
 - exact (m _ paid).
 - exact (carry _ _ _ _ _ _ _ m go).
Qed.
End ArithmeticFusedSelectedObserver.
Print Assumptions ArithmeticFusedSelectedObserver.allocate.
