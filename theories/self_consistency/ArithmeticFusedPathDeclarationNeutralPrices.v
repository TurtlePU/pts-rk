(** The indexed source policy for a physically selected neutral operand.
    Its product shape and the caller's two hidden prices are recovered at
    each selection; the operand keeps its original mark. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallCongruence ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticFusedPathDeclarationSelectedQuery ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationExactLambda
 ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticOffsetSubstitutionSetup ArithmeticOriginalApplicationOccurrences ArithmeticSelectedDeclarationTransport
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedBasis ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticOccurrenceCopyDescent
 ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkQuery ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticRankStampWitness
 ArithmeticFusedSelectedContext ArithmeticUniformStampObservers ArithmeticWorkerBodyLabelledLambda ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedSelectedOperandLookup ArithmeticRankedOccurrenceInduction.
Module ArithmeticFusedPathDeclarationNeutralPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module Rp:=ArithmeticFusedPathDeclarationRecoveredProduct.ArithmeticFusedPathDeclarationRecoveredProduct.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation anc:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation sign:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation mods:=ArithmeticUniformStampObservers.models. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation book:=ArithmeticFusedSelectedTypedMarkQuery.book.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation ask:=(ArithmeticFusedOccurrenceCopyRequests.key(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)true).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption]. Local Ltac take m h law:=let r:=fresh in pose proof(m _ h)as r;rewrite law in r;exact r.
Definition at_node G Q F T A v r p q root s D C V S R W B P w N E b c n x fn arg U o (X:=Settings(dst F T A)S R W B)
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(hit:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))
 (d0:w 3=s 0)(k0:w 4=s 2)(c0:w 1=s 1)(start:derives G(Eq(w 0)(Succ(w 3))))
 (mx:derives G(ready X))(cb:derives G(cm(box w)))(anchor:derives G(anc X P w N E b c n x))
 (site:derives G(orig X N E fn arg U o))(picked:derives G(pick(box w)c fn)):derives G(Rp.is_product V).
Proof.
 pose(st:=and_right _ _ _ anchor). pose(pre0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st))). pose(raised:=addition_left _ _ _ b start).
 assert(context:derives G(pre(prefixes X)(Succ(w 3))(w 1)b E)).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pre0)];eqs|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ pre0))|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))]]].
  eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))];eqs. }
 assert(depth:derives G(Eq(Add(Succ(w 3))b)N))by(eapply transitivity;[apply symmetry;exact raised|apply symmetry;exact(and_left _ _ _ st)]).
 pose(typed:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ site)))).
 eapply(ArithmeticFusedPathDeclarationSelectedQuery.named G(obs X)(box w)N E c fn(pi(o 0)(o 1))_ (and_left _ _ _ mx)cb picked typed).
 intros J f name m hd no;rewrite Rp.product_ren.
 pose(z:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in z.
 pose proof(m _ hit)as h;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in h.
 pose proof(m _ context)as cx;rewrite ArithmeticTypedOffsetPrefix.state_rename in cx;rewrite d0,c0 in cx.
 pose proof(m _ depth)as dd;change(derives J(Eq(Add(Succ(rn f(w 3)))(rn f b))(rn f N)))in dd;rewrite d0 in dd.
 pose(eq:=m _ (and_left _ _ _ anchor)).
 assert(nr:derives J(num(obs(ren f X))name(Add(rn f(s 2))(rn f b)))).
 {rewrite <-k0;eapply ArithmeticFactTransport.transport;[|exact no];repeat first[split|exact tt|apply eq_reflexivity|exact eq]. }
 eapply(Rp.selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z h);[take m mx ArithmeticSelectedStampLeaves.ready_ren|exact cx|exact dd|
 take m site ArithmeticOriginalApplicationOccurrences.origin_ren|exact hd|exact nr].
Qed.

Definition from_shape G Q F T A v r p q root s D C V S R W B P w obs0 Z N E b c n x fn arg U o hf (X:=Settings(dst F T A)S R W B)
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(hit:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))
 (d0:w 3=s 0)(k0:w 4=s 2)(c0:w 1=s 1)(start:derives G(Eq(w 0)(Succ(w 3))))
 (mx:derives G(ready X))(cb:derives G(cm(box w)))(anchor:derives G(anc X P w N E b c n x))(site:derives G(orig X N E fn arg U o))(picked:derives G(pick(box w)c fn))
 (mp:derives G(mods obs0))(room:derives G(Le(ArithmeticRankStampWitness.carrier(obs X))(obs0 1)))(stored:derives G(book X Z w(obs0 31)))(limit:obs0 30=cap X w)
 (typed:derives G(ty(obs X)(w 3)D(w 5)V))(mark:derives G(sign X Z(w 3)D(w 5)V(w 7)(w 6)hf))(neutral:derives G(Not(shape true(w 5))))
 (product:derives G(Rp.is_product V)):derives G(ask obs0(w 3)(w 5)(w 6)(o 3)(o 5)).
Proof.
 eapply(Rp.with_receipt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base hit product).
 intros J f L B0 m eq receipt;unfold ArithmeticFusedOccurrenceCopyRequests.key;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose(Y:=ren f X). pose(ww:=act f w). pose(t:=act f obs0).
 pose proof(m _ typed)as ty0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in ty0.
 pose proof(m _ mark)as mark0;rewrite ArithmeticFusedSelectedTypedMarkWitness.signed_ren in mark0.
 pose(signed0:=ArithmeticFusedPathDeclarationExactLambda.signed_term J Y(rn f Z)(ww 3)(rn f D)(ww 5)(ww 5)(rn f V)(pi L B0)(ww 7)(ww 6)(rn f hf)(eq_reflexivity _ _)eq mark0).
 assert(ty1:derives J(ty(obs Y)(ww 3)(rn f D)(ww 5)(pi L B0)))by(eapply ArithmeticFactTransport.transport;[|exact ty0];eqs).
 eapply(ArithmeticFusedPathDeclarationSelectedQuery.neutral J Y(rn f Z)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)ww t(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)(rn f fn)(rn f arg)(rn f U)(act f o)(rn f D)L B0(rn f(r 7))(rn f hf)).
 - take m mx ArithmeticSelectedStampLeaves.ready_ren.
 - unfold ww,act;rewrite d0,k0,c0;exact receipt.
 - take m cb ArithmeticOccurrenceCopyDescent.models_ren.
 - exact(m _ start).
 - take m anchor ArithmeticFusedSelectedIndexedPosition.anchor_ren.
 - take m site ArithmeticOriginalApplicationOccurrences.origin_ren.
 - take m picked ArithmeticFusedOccurrenceCopyChoice.picked_ren.
 - take m mp ArithmeticUniformStampObservers.models_ren.
 - exact(m _ room).
 - take m stored ArithmeticFusedSelectedTypedMarkQuery.book_ren.
 - change(rn f(obs0 30)=cap Y ww);rewrite limit,ArithmeticFusedSelectedQueryTable.cap_ren;reflexivity.
 - exact ty1.
 - exact signed0.
 - pose proof(m _ neutral)as no;cbn[Not rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no;exact no.
Qed.
Theorem prices G Q F T A v r p q root s D C V S R W B P w obs0 Z hf (X:=Settings(dst F T A)S R W B)
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(hit:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))
 (d0:w 3=s 0)(k0:w 4=s 2)(c0:w 1=s 1)(u0:w 5=s 3)(start:derives G(Eq(w 0)(Succ(w 3))))
 (mx:derives G(ready X))(cb:derives G(cm(box w)))(mp:derives G(mods obs0))(room:derives G(Le(ArithmeticRankStampWitness.carrier(obs X))(obs0 1)))
 (stored:derives G(book X Z w(obs0 31)))(limit:obs0 30=cap X w)
 (mark:derives G(sign X Z(w 3)D(w 5)V(w 7)(w 6)hf))(neutral:derives G(Not(shape true(w 5)))):
 ArithmeticFusedSelectedIndexedBasis.prices G X P w obs0.
Proof.
 intros J f N E b c n x fn arg U o m origin anchor picked. pose(Y:=ren f X). pose(ww:=act f w). pose(t:=act f obs0).
 pose(h:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in h.
 pose proof(m _ hit)as pt0;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in pt0.
 assert(dd:ww 3=rn f(s 0))by(unfold ww,act;rewrite d0;reflexivity).
 assert(kk:ww 4=rn f(s 2))by(unfold ww,act;rewrite k0;reflexivity).
 assert(cc:ww 1=rn f(s 1))by(unfold ww,act;rewrite c0;reflexivity).
 pose proof(m _ mx)as model;rewrite ArithmeticSelectedStampLeaves.ready_ren in model.
 pose proof(m _ cb)as chart;rewrite ArithmeticOccurrenceCopyDescent.models_ren in chart.
 pose(product:=at_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h pt0 dd kk cc(m _ start)model chart anchor origin picked).
 eapply(from_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h pt0 dd kk cc(m _ start)model chart anchor origin picked).
 - take m mp ArithmeticUniformStampObservers.models_ren.
 - exact(m _ room).
 - take m stored ArithmeticFusedSelectedTypedMarkQuery.book_ren.
 - change(rn f(obs0 30)=cap Y ww);rewrite limit,ArithmeticFusedSelectedQueryTable.cap_ren;reflexivity.
 - change(derives J(ty(obs Y)(rn f(w 3))(rn f D)(rn f(w 5))(rn f V)));rewrite d0,u0;eapply and_left;do 2 eapply and_right;exact pt0.
 - take m mark ArithmeticFusedSelectedTypedMarkWitness.signed_ren.
 - pose proof(m _ neutral)as no;cbn[Not rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no;exact no.
 - exact product.
Qed.
End ArithmeticFusedPathDeclarationNeutralPrices.
Print Assumptions ArithmeticFusedPathDeclarationNeutralPrices.prices.
