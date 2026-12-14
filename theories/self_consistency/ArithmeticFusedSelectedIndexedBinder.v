(** A retained binder activates its original typed annotation and body
    in the physical result; its body uses the raised actual operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankStampWitness
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticFusedZeroHead ArithmeticOccurrenceCopyDescent
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampViews ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView
 ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedFinite ArithmeticFusedSelectedPathStart
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticOffsetSubstitutionSetup ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation tag:=ArithmeticSelectedStampViews.btag. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation stored:=ArithmeticFusedSelectedIndexedActivation.entry.
Local Abbreviation chart:=ArithmeticFusedSelectedIndexedActivation.book. Local Abbreviation fee:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rank X:=(ArithmeticRankStampWitness.entry(obs X)(ranks X)).
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation occ:=ArithmeticFusedSelectedIndexedQuery.occurrence. Local Abbreviation res:=ArithmeticFusedSelectedIndexedPath.resources.
Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Definition outputs Z W n a l b r:=And(stored Z W n a l)(stored Z W(Succ n)b r).
Lemma outputs_ren Z W n a l b r f:rename_formula f(outputs Z W n a l b r)=outputs(rn f Z)(rn f W)(rn f n)(rn f a)(rn f l)(rn f b)(rn f r).
Proof. unfold outputs,stored,ArithmeticFusedSelectedIndexedActivation.active;cbn[rename_formula];rewrite !ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Theorem at_fields G X Z P w J N E b c n x A t U V l r fl fr g i v o bit z h W rootT T ga ha gt ht
 (M:derives G(ready X))(F:derives G(funded X P w))(B:derives G(cm(box w)))(P0:derives G(res X w))(aux:derives G(chart X Z P w J))
 (bas:derives G(ty(obs X)(w 0)(w 1)(w 12)rootT))(typed:derives G(ty(obs X)N E(binary(tag bit)A t)T))(nf0:derives G(nf(obs X)N(binary(tag bit)A t)))
 (ann:derives G(sorted(obs X)N E A z h))(body:derives G(ty(obs X)(Succ N)(xt E A)t W))
 (H:derives G(occ X P w N E b c n x(binary(tag bit)A t)(bind g i l r)(binary(tag bit)U V)(bind v o fl fr)))
 (L:derives G(row X Z N E A(unary TSort z)l))(R:derives G(row X Z(Succ N)(xt E A)t W r))
 (rankL:derives G(rank X N A l ga ha))(rankR:derives G(rank X(Succ N)t r gt ht)):
 derives G(outputs J(fee X w)n U fl V fr).
Proof.
 pose(mode:=if bit then ArithmeticBinaryConstructors.LamNode else ArithmeticBinaryConstructors.PiNode).
 assert(annN:derives G(nf(obs X)N A))by(eapply(ArithmeticFusedZeroHead.first G(obs X)mode N A t);[eapply and_left;exact M|destruct bit;exact nf0]).
 assert(termN:derives G(nf(obs X)(Succ N)t))by(destruct bit;first[exact(ArithmeticFusedZeroHead.second G(obs X)ArithmeticBinaryConstructors.LamNode N A t(and_left _ _ _ M)nf0)|exact(ArithmeticFusedZeroHead.second G(obs X)ArithmeticBinaryConstructors.PiNode N A t(and_left _ _ _ M)nf0)]).
 eapply(ArithmeticFusedSelectedIndexedPath.binder G X P w N E b c n x A t z h W V U v o l r fl fr bit g i T rootT _ M B P0 F bas typed annN ann body H).
 intros K f y mv0 first second;rewrite outputs_ren,ArithmeticFusedSelectedQueryTable.cap_ren;pose(Y:=ren f X);pose(ww:=rr f w);pose(Pf:=rp f P).
 pose proof(mv0 _ aux)as ax;unfold chart in ax;rewrite ArithmeticFusedSelectedIndexedFinite.book_ren in ax.
 pose proof(mv0 _(and_left _ _ _ ann))as ta;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ta.
 pose proof(mv0 _ body)as tb;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tb.
 pose proof(mv0 _ L)as la;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticArgumentPruning.unary_rename in la.
 pose proof(mv0 _ R)as lb;rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename in lb.
 pose proof(mv0 _ annN)as na;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in na;pose proof(mv0 _ termN)as nb;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nb.
 pose proof(mv0 _ rankL)as ra;unfold rank in ra;rewrite ArithmeticRankedRedexProgram.fact_rename in ra.
 pose proof(mv0 _ rankR)as rb;unfold rank in rb;rewrite ArithmeticRankedRedexProgram.fact_rename in rb.
 apply and_intro.
 - eapply(ArithmeticFusedSelectedIndexedActivation.put K Y(rn f Z)Pf ww(rn f J)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)(rn f A)(rn f l)(rn f U)(rn f fl)(unary TSort(rn f z))(rn f ga)(rn f ha)ax).
   apply and_intro;[exact first|apply and_intro;[exact la|apply and_intro;[exact ta|apply and_intro;[exact na|exact ra]]]].
 - eapply(ArithmeticFusedSelectedIndexedActivation.put K Y(rn f Z)Pf ww(rn f J)(Succ(rn f N))(xt(rn f E)(rn f A))(Succ(rn f b))(Succ(rn f c))(Succ(rn f n))y(rn f t)(rn f r)(rn f V)(rn f fr)(rn f W)(rn f gt)(rn f ht)ax).
   apply and_intro;[exact second|apply and_intro;[exact lb|apply and_intro;[exact tb|apply and_intro;[exact nb|exact rb]]]].
Qed.
End ArithmeticFusedSelectedIndexedBinder.
Print Assumptions ArithmeticFusedSelectedIndexedBinder.at_fields.
