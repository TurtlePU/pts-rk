(** On the named hidden-classifier read, expose the original weak-head
    path to the first product and the two counted reductions of its parts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticLiftedPassConstructors ArithmeticRetainedRouteSyntax ArithmeticFusedSymbolicSelectedFire ArithmeticGuardedSubstitutionSweep ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticStandardViews ArithmeticStandardChainSyntax
 ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticDomainSyntax
 ArithmeticFusedSymbolicReadProduct ArithmeticFusedSymbolicReadPath ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedZeroFrameProvider.
Module ArithmeticFusedSymbolicClassifierHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi).
Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product. Local Abbreviation dev:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation hp:=ArithmeticHeadPathProgram.fact. Local Abbreviation std:=ArithmeticStandardProgram.fact. Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Record observation G n old dom cod d:=Head {
 original:term; auxiliary:term; heads:term; standard:term; raw:term; normal:term; paths:term; table:term;
 models:derives G (chain original auxiliary heads standard raw normal paths table);
 left:term;right:term;count:term;left_count:term;right_count:term;
 price:derives G (Le (Add count (Add left_count right_count))d);
 head_path:derives G (hp heads paths n old count (pi left right));
 domain_path:derives G (std standard table n left left_count dom);
 codomain_path:derives G (std standard table (Succ n) right right_count cod) }.
Definition select G n L t U V d old terminal dom cod lift X (p:prod G n L t U V d old terminal dom cod lift)
 (go:forall J f,mv G J f->observation J (rn f n)(rn f old)(rn f dom)(rn f cod)(rn f d)->derives J (rename_formula f X)):derives G X.
Proof.
 destruct p as [path same shift0 subA subB];destruct path as [A R mr sr tr O N C S V0 T H F graphs cost bound red0].
 assert (red:derives G (std S F n old cost (pi dom cod))) by (eapply ArithmeticFactTransport.transport;[|exact red0];repeat first [split|apply eq_reflexivity|exact same|exact tt]).
 pose (view:=ArithmeticStandardViews.node_view G ArithmeticBinaryConstructors.PiNode S F C H n old cost dom cod
 (ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ graphs) red).
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 5);[|exact view];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F0::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 5 G S F0);pose (rows:=here K F0) end.
 pose (g:=fun i=>5+i);eapply (go _ g m);refine (Head _ _ _ _ _ _ (rn g O)(rn g N)(rn g C)(rn g S)(rn g V0)(rn g T)(rn g H)(rn g F) _ (Var 4)(Var 3)(Var 2)(Var 1)(Var 0) _ _ _ _).
 - pose proof (m _ graphs) as hh;rewrite ArithmeticStandardChainSyntax.chain_rename in hh;exact hh.
 - eapply left_equality;[eapply and_left;exact rows|exact (m _ bound)].
 - do 3 eapply and_right;exact rows.
 - eapply and_left;eapply and_right;exact rows.
 - eapply and_left;do 2 eapply and_right;exact rows.
Qed.
Definition product_up G n L t U V d old terminal dom cod lift J f (m:mv G J f)(p:prod G n L t U V d old terminal dom cod lift):
 prod J (rn f n)(rn f L)(rn f t)(rn f U)(rn f V)(rn f d)(rn f old)(rn f terminal)(rn f dom)(rn f cod)(rn f lift).
Proof.
 destruct p as [red eq0 shift0 a b];refine (ArithmeticFusedSymbolicReadProduct.Product _ _ _ _ _ _ _ _ _ _ _ _
 (ArithmeticFusedSymbolicReadProduct.moved _ _ _ _ _ _ _ _ _ _ _ m red) _ _ _ _).
 - pose proof (m _ eq0) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e;exact e.
 - pose proof (m _ shift0) as e;rewrite ArithmeticCheckerFacts.fact_rename in e;destruct red;exact e.
 - pose proof (m _ a) as e;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in e;destruct red;exact e.
 - pose proof (m _ b) as e;rewrite ArithmeticCheckerFacts.fact_rename in e;destruct red;exact e.
Defined.
Import ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation env:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation fire:=ArithmeticFusedSymbolicSelectedFire.joined.
Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation copies:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Theorem at_firing G X K p n E A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Z
 (mp:derives G (conditions(obs X)))(mk:derives G (copies K))(idx:derives G (num K c Zero))
 (src:derives G (origin X (Succ n)(env E (pi A B))(var c)x (pi U V) s))(hu:derives G (typed (obs X) n E (lam A body)(pi A B)))
 (T:derives G (tables(pass p)))(M:derives G (mod ((pass p)3)((pass p)2)))
 (hit:derives G (fire p K Zero (lam A body) weight x xl outer t tag z n body r k m u a x0 b0 y b v lab))
 (go:forall J f old new terminal dom cod lift,mv G J f->
 dev J (rn f n)(rn f B)(rn f v) old new->
 prod J (rn f n)(rn f(lam A body))(rn f(s 6))(rn f U)(rn f V)(rn f(s 7)) old terminal dom cod lift->
 observation J (rn f n) old dom cod (rn f(s 7))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicFiringProduct.at_firing G X K p n E A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Z mp mk idx src hu T M hit).
 intros J f old new terminal dom cod lift w adv packet.
 eapply (select J _ _ _ _ _ _ _ _ _ _ _ _ packet);intros K1 g w1 head0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in head0.
 eapply (go K1 (fun i=>g(f i)) (rn g old)(rn g new)(rn g terminal)(rn g dom)(rn g cod)(rn g lift) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ w w1)).
 - pose proof (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ w1 adv) as z0;repeat rewrite rename_term_comp in z0;exact z0.
 - pose proof (product_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ w1 packet) as z0;repeat rewrite rename_term_comp in z0;exact z0.
 - exact head0.
Qed.
End ArithmeticFusedSymbolicClassifierHead.
Print Assumptions ArithmeticFusedSymbolicClassifierHead.at_firing.
