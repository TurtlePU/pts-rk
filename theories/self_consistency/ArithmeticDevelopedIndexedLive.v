(** A hidden classifier starts its actual pass at the paid cap, including
    at nonzero cutoffs. Both lexical parent stamps are constructed from
    their original typings. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticSelectedStampStorage ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticRankedSubstitutionSupply ArithmeticStampCopyGuardedSource ArithmeticTypedGuardedContractum ArithmeticFusedSelectedObserver ArithmeticFusedSelectedLive
 ArithmeticFusedSelectedQueryStart ArithmeticProjectedRawInput ArithmeticDevelopedIndexedRank ArithmeticParallelPassObservation ArithmeticObservedPassScope
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDomainSyntax.
From Stdlib Require Import Lists.List.
Module ArithmeticDevelopedIndexedLive.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation size:=ArithmeticSelectedStampStorage.size. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation model0 W R:=(model W R(Succ W)).
Local Abbreviation slots:=ArithmeticDevelopedIndexedRank.slots. Local Abbreviation parents:=ArithmeticStampCopyGuardedSource.origins.
Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep. Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active. Local Abbreviation stamp:=ArithmeticFusedSelectedLive.exact_stamp.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation cost:=ArithmeticObservedPassScope.cost.
Definition owners X Y (i:nat):=match i with
 |0=>size(obs X)|1=>selections X|2=>syntax_bound(obs X)|3=>syntax_table(obs X)|4=>binders X|5=>size(obs Y)|6=>selections Y|7=>syntax_bound(obs Y)|8=>syntax_table(obs Y)|_=>binders Y end.
Definition offer G control d n y Z:=forall J f p mark flag,mv G J f->derives J(active p(act f control)(rn f d)(rn f n)(rn f y)Zero)->
 derives J(stamp p(rn f d)(rn f n)(rn f y)mark Zero flag)->derives J(rename_formula f Z).
(** Preserve the actual copy tables and the identities of both original
    marks for occurrence queries about the freshly substituted term. *)
Definition origin G X Y n k u T l h arg flag i d y W R control Z:=forall I M J f s o p B mark out,
 mv G J f->(forall j,s j=rn f(slots X Y n k u T l h arg flag i d y W R I M j))->
 (forall j,o j=rn f(owners X Y j))->ArithmeticFusedSelectedObserver.packet J p s o(cost(act f control))B mark out->
 derives J(active(keep p s o)(act f control)(rn f d)(rn f n)(rn f y)Zero)->
 derives J(stamp(keep p s o)(rn f d)(rn f n)(rn f y)mark Zero out)->derives J(rename_formula f Z).
Theorem observed G X Y n k C D u T l h arg flag i d y W R control Z (MX:derives G(ready X))(MY:derives G(ready Y))
 (big:derives G(payload X(Succ n)C T Zero l h))(dec:derives G(sel(obs X)(selections X)(Succ n)k T l i))
 (operand:derives G(payload Y n D u i arg flag))(credit:derives G(Le i d))(su:sc G n u)(sy:sc G n y)
 (mr:derives G(model0 W R))(sub:derives G(fact R(Succ W)Substitute[k;u;T;y]))(pass:derives G(fr control))(go:origin G X Y n k u T l h arg flag i d y W R control Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedIndexedRank.family G X Y n k C D u T l h arg flag i d y W R Z MX MY big dec operand credit su sy mr sub).
 intros I M J f F m fam;pose(q:=slots X Y n k u T l h arg flag i d y W R I M). pose(o:=owners X Y).
 assert(orig:derives G(parents q o))by(apply and_intro;[exact(ArithmeticTypedGuardedContractum.guarded G X(Succ n)C T Zero l h MX big)|exact(ArithmeticTypedGuardedContractum.guarded G Y n D u i arg flag MY operand)]).
 eapply(ArithmeticFusedSelectedObserver.allocate J(act f q)(act f o)F(rn f(cost control))(rn f d)_ fam);
 [pose proof(m _ orig)as a;rewrite ArithmeticStampCopyGuardedSource.origins_ren in a;exact a|reflexivity|apply reflexive|].
 intros K g p B label fl more packet;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(mg:=join _ _ _ _ _ m more). pose(fg:=fun j=>g(f j)). pose(s:=act g(act f q)). pose(t:=act g(act f o)).
 rewrite rename_term_comp,ArithmeticObservedPassScope.cost_ren in packet.
 pose proof(mg _ pass)as pass0;rewrite ArithmeticParallelPassObservation.frame_rename in pass0.
 pose(live:=ArithmeticFusedSelectedLive.at_pass K p s t(act fg control)B label fl packet pass0).
 pose(mark:=ArithmeticFusedSelectedLive.literal K p s t(cost(act fg control))B label fl packet).
 clearbody live mark.
 eapply(go I M K fg s t p B label fl mg);[intro j1;exact(rename_term_comp (q j1) g f)|intro j1;exact(rename_term_comp (o j1) g f)|exact packet| |].
 - change(derives K(active(keep p s t)(act fg control)(rn g(rn f d))(rn g(rn f n))(rn g(rn f y))Zero))in live.
   rewrite !rename_term_comp in live;exact live.
 - change(derives K(stamp(keep p s t)(rn g(rn f d))(rn g(rn f n))(rn g(rn f y))label Zero fl))in mark.
   rewrite !rename_term_comp in mark;exact mark.
Qed.
Theorem at_marks G X Y n k C D u T l h arg flag i d y W R control Z (MX:derives G(ready X))(MY:derives G(ready Y))
 (big:derives G(payload X(Succ n)C T Zero l h))(dec:derives G(sel(obs X)(selections X)(Succ n)k T l i))
 (operand:derives G(payload Y n D u i arg flag))(credit:derives G(Le i d))(su:sc G n u)(sy:sc G n y)
 (mr:derives G(model0 W R))(sub:derives G(fact R(Succ W)Substitute[k;u;T;y]))(pass:derives G(fr control))(go:offer G control d n y Z):derives G Z.
Proof.
 eapply(observed G X Y n k C D u T l h arg flag i d y W R control Z MX MY big dec operand credit su sy mr sub pass).
 intros I M J f s o p B mark out m _ _ _ live literal;exact(go J f(keep p s o)mark out m live literal).
Qed.
End ArithmeticDevelopedIndexedLive.
Print Assumptions ArithmeticDevelopedIndexedLive.at_marks.
