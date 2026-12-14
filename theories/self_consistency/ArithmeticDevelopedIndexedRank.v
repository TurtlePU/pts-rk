(** Rank a hidden classifier after substitution at any retained cutoff.
    The substituted operand and the classifier can come from different
    original typing observers. Their common datum is the grade of the
    declaration being replaced. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticHereditaryNormalSetup
 ArithmeticRankStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSelectedStampPrefixSupply
 ArithmeticRankedSubstitutionSupply ArithmeticFusedSymbolicClassifierRank ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels
 ArithmeticProjectedRawInput ArithmeticModelCarrier ArithmeticFusedZeroSelection ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDomainSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticDevelopedIndexedRank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation cap:=ArithmeticRankStampWitness.carrier. Local Abbreviation size:=ArithmeticSelectedStampStorage.size.
Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation model0 W R:=(model W R(Succ W)).
Local Abbreviation ranked:=ArithmeticFusedSymbolicClassifierRank.ranked.
Definition slots X Y n k u T l h arg flag i d y W R C M j:=match j with
 |0=>cap(obs X)|1=>ranks X|2|21=>syntax_table(obs X)|3=>Succ(syntax_bound(obs X))|6=>M|7=>C|9=>d|10=>i|11=>arg|12=>flag|13=>W|14=>R|17=>u
 |18=>size(obs X)|19=>selections X|20=>syntax_bound(obs X)|22=>cap(obs Y)|23=>ranks Y|24=>syntax_table(obs Y)|25=>Succ(syntax_bound(obs Y))
 |26|35=>n|29=>Succ n|30=>T|31=>l|33=>h|34=>k|36=>y|_=>Zero end.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let w:=constr:(and_right _ _ _ H)in get w].
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition family G X Y n k C D u T l h arg flag i d y W R Z (MX:derives G(ready X))(MY:derives G(ready Y))
 (big:derives G(payload X(Succ n)C T Zero l h))(dec:derives G(sel(obs X)(selections X)(Succ n)k T l i))
 (operand:derives G(payload Y n D u i arg flag))(credit:derives G(Le i d))(su:sc G n u)(sy:sc G n y)
 (mr:derives G(model0 W R))(sub:derives G(fact R(Succ W)Substitute[k;u;T;y]))
 (go:forall C0 M0 J f F,mv G J f->ArithmeticRankedSubstitutionSupply.source J (act f(slots X Y n k u T l h arg flag i d y W R C0 M0))F->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct su as [I [O [mi su]]]. destruct sy as [J [S0 [ms sy]]].
 pose(q:=slots X Y n k u T l h arg flag i d y W R J S0).
 eapply(ArithmeticSelectedStampPrefixSupply.offset G (Add(cap(obs X))I) Zero);intros K f E m room _ setup.
 pose(F:=ArithmeticTypingOffsetParameters.substitutions E). pose(ok:=ArithmeticTypingOffsetModels.substitution_conditions K E setup).
 pose proof(ArithmeticTypingOffsetModels.source_input_bound K E setup)as fit;rewrite room in fit;cbn [rename_term]in fit.
 pose(t:=act f q).
 assert(fam:ArithmeticRankedSubstitutionSupply.source K t F).
 { constructor.
   - exact ok.
   - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact fit].
   - eapply(ArithmeticModelCarrier.original_fact K(rn f I)_ (rn f O));[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact fit]|lift m mi model_rename|apply ArithmeticOffsetSubstitutionSetup.source_model;exact ok|lift m su fact_rename].
   - pose(g:=and_left _ _ _ (and_right _ _ _ MY));unfold ArithmeticRankStampWitness.graph in g;lift m g ArithmeticRankedRedexProgram.model_rename.
   - pose(a:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ operand)));unfold ArithmeticRankStampWitness.entry in a;lift m a ArithmeticRankedRedexProgram.fact_rename.
   - apply zero.
   - apply imp_intro,under;exact(m _ credit).
   - pose(g:=and_left _ _ _ (and_right _ _ _ MX));unfold ArithmeticRankStampWitness.graph in g;lift m g ArithmeticRankedRedexProgram.model_rename.
   - pose(b:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ big)));unfold ArithmeticRankStampWitness.entry in b;lift m b ArithmeticRankedRedexProgram.fact_rename.
   - apply zero.
   - pose(g:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ MX))));lift m g ArithmeticSelectedStampProgram.model_rename.
   - pose(raw:=original_model _ _ (and_left _ _ _ MX));lift m raw model_rename.
   - unfold sel in dec;lift m dec ArithmeticSelectedStampProgram.selected_rename.
   - lift m mr model_rename.
   - lift m sub fact_rename.
   - lift m ms model_rename.
   - lift m sy fact_rename. }
 exact(go J S0 K f F m fam).
Qed.
Theorem at_marks G X Y n k C D u T l h arg flag i d y W R Z (MX:derives G(ready X))(MY:derives G(ready Y))
 (big:derives G(payload X(Succ n)C T Zero l h))(dec:derives G(sel(obs X)(selections X)(Succ n)k T l i))
 (operand:derives G(payload Y n D u i arg flag))(credit:derives G(Le i d))(su:sc G n u)(sy:sc G n y)
 (mr:derives G(model0 W R))(sub:derives G(fact R(Succ W)Substitute[k;u;T;y]))
 (go:forall J f,mv G J f->ranked J(rn f d)(rn f n)(rn f y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(family G X Y n k C D u T l h arg flag i d y W R Z MX MY big dec operand credit su sy mr sub).
 intros J S0 K f F m fam;pose(t:=act f(slots X Y n k u T l h arg flag i d y W R J S0)).
 eapply(ArithmeticFusedSymbolicClassifierRank.realize K t F _ fam (ArithmeticRankedSubstitutionSupply.scope_model _ _ _ fam) eq_refl).
 intros L g more rank;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 change(ranked L(rn g(rn f d))(rn g(rn f n))(rn g(rn f y)))in rank;rewrite !rename_term_comp in rank.
 exact(go L _ (join _ _ _ _ _ m more)rank).
Qed.
End ArithmeticDevelopedIndexedRank.
Print Assumptions ArithmeticDevelopedIndexedRank.at_marks.
