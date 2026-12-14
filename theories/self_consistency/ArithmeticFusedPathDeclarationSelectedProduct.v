(** Read the selected source declaration as a product from the actual
    product classifier of the replacement. No application at the
    cutoff is required. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticRankedLookupInterfaces ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticModelCarrier ArithmeticFactTransport
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOperations ArithmeticTypingOffsetOrigin ArithmeticFixedOriginInterpretation ArithmeticTypedOffsetPrefix ArithmeticSelectedDeclarationTransport
 ArithmeticOffsetShiftNodeView ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationMatchedProducts ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationSourcePrefix
 ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedPathDeclarationLookupProvider ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSelectedSort ArithmeticFusedPathDeclarationAllocation
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicVariableDepth
 ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening.
Module ArithmeticFusedPathDeclarationSelectedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module R:=ArithmeticFusedPathDeclarationProductReceipt.ArithmeticFusedPathDeclarationProductReceipt.
Module M:=ArithmeticFusedPathDeclarationMatchedProducts.ArithmeticFusedPathDeclarationMatchedProducts. Module P:=ArithmeticFusedPathDeclarationProductTransport.ArithmeticFusedPathDeclarationProductTransport.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead. Module S:=ArithmeticFusedPathDeclarationSourcePrefix.ArithmeticFusedPathDeclarationSourcePrefix.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation get Q C k U:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;U]).
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Local Opaque iterate.
Record inputs G F n0 D0 k n C D Z Y L H g gv:=Inputs {
 cfg:derives G(cond F);depth:derives G(Eq(Add n0 k)n);
 prefix0:derives G(pre F n0 D0(Succ k)C);prefix1:derives G(pre F n0 D0 k D);
 limit:derives G(Le(Succ k)(O.amount F));size0:derives G(Le C(seed F));size1:derives G(Le D(seed F));
 form:derives G(ty(src F)n0 D0 Z(srt g));norm:derives G(nf(src F)n0 Z);price:derives G(num(src F)g gv);
 lookup:derives G(get(dst F)C k Y);first:derives G(off F Zero(Succ k)Z Y);second:derives G(off F Zero k Z(pi L H)) }.
Arguments Inputs {G F n0 D0 k n C D Z Y L H g gv} _ _ _ _ _ _ _ _ _ _ _ _ _.
Definition later G F n0 D0 k n C D Z Y L H g gv J f (m:mv G J f)(a:inputs G F n0 D0 k n C D Z Y L H g gv):
 inputs J(O.rename_parameters f F)(rn f n0)(rn f D0)(rn f k)(rn f n)(rn f C)(rn f D)(rn f Z)(rn f Y)(rn f L)(rn f H)(rn f g)(rn f gv).
Proof.
 destruct a as [ok dep p0 p1 bound csize dsize t nor val lk l r]. constructor;first[exact(m _ dep)|exact(m _ bound)|exact(m _ csize)|exact(m _ dsize)|take m ok ArithmeticTypingOffsetSetup.conditions_rename|
 take m p0 ArithmeticTypedOffsetPrefix.state_rename|take m p1 ArithmeticTypedOffsetPrefix.state_rename|take m nor ArithmeticHereditaryNormalSyntax.normal_rename|
 unfold num in val|-*;take m val fact_rename|take m lk fact_rename|take m l ArithmeticTypingOffsetOrigin.offset_rename|
 pose proof(m _ t)as tt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in tt;exact tt|
 pose proof(m _ r)as rr;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in rr;exact rr].
Qed.
Definition assemble G F n0 D0 k n C D Z Y L H g gv A B U V (a:inputs G F n0 D0 k n C D Z Y L H g gv)
 (original:derives G(Eq Z(pi A B)))(entry:derives G(Eq Y(pi U V))):derives G(R.receipt(dst F)n k C D L H g).
Proof.
 destruct a as [ok dep p0 p1 bound csize dsize t nor val lk l r].
 assert(lt0:derives G(off F Zero(Succ k)Z(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact l];eqs).
 assert(lk0:derives G(get(dst F)C k(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact lk];eqs).
 pose(formed:=ArithmeticFusedPathDeclarationSourceGrade.offset_type G F n0 D0 Z g gv(Succ k)C(pi U V)ok t val p0 lt0 bound csize).
 pose(dep0:=ArithmeticFusedSymbolicVariableDepth.lift G n0 k n(Succ k)(Succ n)dep(eq_reflexivity _ _)(eq_reflexivity _ _)).
 assert(well:derives G(ty(dst F)(Succ n)C(pi U V)(srt g)))by(eapply ArithmeticFactTransport.transport;[|exact formed];eqs).
 eapply(M.common _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ok dep p0 p1 bound csize dsize t nor original lt0 r).
 intros J f a i b j m pair;rewrite R.receipt_ren. pose proof(m _ lk0)as decl;rewrite fact_rename in decl;cbn[map]in decl;rewrite ArithmeticBinaryConstructors.binary_rename in decl.
 pose proof(m _ well)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in ty0.
 eapply R.pack;apply and_intro;[exact decl|apply and_intro;[exact ty0|exact pair]].
Qed.
Definition recognize G F n0 D0 k n C D Z Y L H g gv A B (a:inputs G F n0 D0 k n C D Z Y L H g gv)
 (original:derives G(Eq Z(pi A B))):derives G(R.receipt(dst F)n k C D L H g).
Proof.
 pose(left:=first _ _ _ _ _ _ _ _ _ _ _ _ _ _ a). pose(mf:=cfg _ _ _ _ _ _ _ _ _ _ _ _ _ _ a).
 assert(offset:derives G(off F Zero(Succ k)(pi A B)Y))by(eapply ArithmeticFactTransport.transport;[|exact left];eqs).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.PiNode _ _ _ _ Zero(Succ k)A B Y(ArithmeticTypingOffsetOperations.offset_model _ _ mf)offset)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite R.receipt_ren. pose(f:=fun i=>2+i).
 match goal with |-derives (?U::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(O.offset_bound F)U);pose(shape:=and_left _ _ _ (here K U))end.
 pose proof(m _ original)as os;cbn[rename_formula]in os;rewrite ArithmeticBinaryConstructors.binary_rename in os.
 eapply(assemble _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m a)os shape).
Qed.
Definition at_offsets G F n0 D0 k n C D Z Y L H g gv (a:inputs G F n0 D0 k n C D Z Y L H g gv):derives G(R.receipt(dst F)n k C D L H g).
Proof.
 eapply(P.reflect _ _ _ _ _ _ _ _ (cfg _ _ _ _ _ _ _ _ _ _ _ _ _ _ a)(second _ _ _ _ _ _ _ _ _ _ _ _ _ _ a)).
 intros J f A B m shape _ _;rewrite R.receipt_ren;eapply(recognize _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m a)shape).
Qed.
Definition inputs_at_lookup G Q F T A v r p q root s D C V0 L B X Y
 (b:H.basis G Q F T A(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(product:derives G(Eq V0(pi L B)))
 (mx:derives G(conditions X))(size:derives G(Le(syntax_bound X)(iterate 433 v)))(lk:derives G(get X(s 1)(s 2)Y))(offset:derives G(off F Zero(Succ(s 2))(r 3)Y)):
 inputs G F(r 0)(r 1)(s 2)(s 0)(s 1)D(r 3)Y L B(r 7)(r 8).
Proof.
 pose(ready:=H.ready b). pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(state:=and_left _ _ _ (H.physical b)). pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical b))). pose(w:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (H.physical b)))).
 pose(bounds:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ state). pose(bc:=and_left _ _ _ (and_right _ _ _ bounds)).
 pose(root_size:=transitive _ _ _ _ (ArithmeticFusedPathDeclarationSelectedSort.context_order _ _ _ _ _ _ _ _ hit)bc).
 pose(prefix:=S.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready(and_left _ _ _ (H.start b))(H.cut0 b)(H.ctx b)root_size hit).
 pose(op:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state)))))).
 pose(room:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ ready(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]0 op))).
 pose(pay:=transitive _ _ _ _ size(transitive _ _ _ _ (height_monotone 433 3413 ltac:(lia) G v)(and_left _ _ _ (H.funds b)))).
 pose(at_dst:=ArithmeticModelCarrier.original_fact G(syntax_bound X)(O.out_bound F)(syntax_table X)(O.out_original F)Lookup[s 1;s 2;Y]pay
 (original_model _ _ mx)(original_model _ _ (and_left _ _ _ (and_right _ _ _ ready)))lk).
 pose(start:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(cover:=and_left _ _ _ (and_right _ _ _ start)). pose(target:=and_left _ _ _ point).
 constructor;[exact mf|exact(and_left _ _ _ prefix)|exact(and_right _ _ _ prefix)|exact(and_left _ _ _ target)|exact room|exact(S.room _ _ _ _ _ _ _ _ ready bc)|
 exact(M.target_size _ _ _ _ _ _ _ _ _ ready w bc)|exact(and_left _ _ _ cover)|exact(and_right _ _ _ cover)|exact(and_right _ _ _ (and_right _ _ _ start))|exact at_dst|exact offset|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ target))];eqs.
Qed.
Definition at_lookup G Q F T A v r p q root s D C V0 L B X Y
 (b:H.basis G Q F T A(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(product:derives G(Eq V0(pi L B)))
 (mx:derives G(conditions X))(size:derives G(Le(syntax_bound X)(iterate 433 v)))(lk:derives G(get X(s 1)(s 2)Y))(offset:derives G(off F Zero(Succ(s 2))(r 3)Y)):
 derives G(R.receipt(dst F)(s 0)(s 2)(s 1)D L B(r 7)).
Proof.
 exact(at_offsets G F(r 0)(r 1)(s 2)(s 0)(s 1)D(r 3)Y L B(r 7)(r 8)
 (inputs_at_lookup G Q F T A v r p q root s D C V0 L B X Y b point product mx size lk offset)).
Qed.
Theorem physical G Q F T A v r p q root s D C V0 L B
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(product:derives G(Eq V0(pi L B))):
 derives G(R.receipt(dst F)(s 0)(s 2)(s 1)D L B(r 7)).
Proof.
 eapply(ArithmeticFusedPathDeclarationLookupProvider.provide _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 intros J f X Y m mx size lk offset;rewrite R.receipt_ren.
 pose(b:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in b.
 pose proof(m _ point)as pt0;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in pt0. pose proof(m _ product)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 exact(at_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b pt0 shape mx size lk offset).
Qed.
End ArithmeticFusedPathDeclarationSelectedProduct.
Print Assumptions ArithmeticFusedPathDeclarationSelectedProduct.physical.
