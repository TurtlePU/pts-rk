(** A product-valued result independent of the last argument has the
    same two prices before and after that argument is applied. The
    supplied independence witness is an ordinary raw weakening. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticFusedSelectedResultShiftRead ArithmeticFusedSelectedResultWeakening ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare
 ArithmeticDevelopedReadbackAgreement ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticGreedyClassifierGrades ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin ArithmeticApplicationGradeDecoration ArithmeticShiftCancellation ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedResultIndependent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation sort:=(unary TSort). Local Abbreviation app:=(binary TApp).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac get h:=first [exact h|exact(and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h)in get v].
Local Ltac re h law:=let x:=fresh in pose proof h as x;rewrite law in x;exact x.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition from_image G Q P Y n D U g q L H V W a i b j c x d y (mq:derives G(conditions Q))(mp:derives G(conditions P))(my:derives G(models Y))
 (sd:derives G(sorted Q n D U g q))(nd:derives G(nf P n U))
 (before:derives G(ranks Q n D L H a i b j))(after:derives G(ranks Y(Succ n)(xt D U)V W c x d y))
 (image:wit G Shift[Zero;pi L H;pi V W]):derives G(And(Eq i x)(Eq j y)).
Proof.
 eapply(ArithmeticDevelopedReadbackAgreement.together G Q P Zero _ mq mp);intros J f K m mk iq ip _;cbn [rename_formula].
 pose(act:=wm _ _ _ _ _ m image);cbn [map] in act;rewrite !ArithmeticBinaryConstructors.binary_rename in act.
 pose proof(m _ after)as second;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in second.
 refine(ArithmeticFusedSelectedResultWeakening.compare J K(rename_parameters f Y)(rn f n)(rn f D)(rn f U)(rn f g)(rn f q)(rn f L)(rn f H)(rn f V)(rn f W)
 (rn f a)(rn f i)(rn f b)(rn f j)(rn f c)(rn f x)(rn f d)(rn f y)mk ltac:(re(m _ my)ArithmeticTypedSourceTransfer.models_rename) _ _ _ second act).
 - eapply ArithmeticGreedyClassifierGrades.lift_sort;[exact iq|re(m _ sd) ArithmeticWorkerBodyLabelledLambda.sorted_rename].
 - eapply(ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f P)K ArithmeticNormalizedProgram.Normal _ ip);re(m _ nd) ArithmeticHereditaryNormalSyntax.normal_rename.
 - eapply ArithmeticRankedLookupInterfaces.copy;[exact iq|re(m _ before) ArithmeticRankedLookupInterfaces.grades_ren].
Qed.
Definition compare G Q P Y n D U g q L H V W a i b j c x d y base s h A result_sort
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(my:derives G(models Y))
 (sd:derives G(sorted Q n D U g q))(nd:derives G(nf P n U))(normal:derives G(nf P(Succ n)(pi V W)))
 (before:derives G(ranks Q n D L H a i b j))(after:derives G(ranks Y(Succ n)(xt D U)V W c x d y))(well:derives G(ty Q n D(pi L H)result_sort))
 (old:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;A;pi V W;s]))(read:derives G(rd Q n s h(pi L H)))
 (independent:wit G Shift[Zero;base;pi V W]):derives G(And(Eq i x)(Eq j y)).
Proof.
 destruct independent as [C [R [raw shifted]]]. pose(eq0:=ArithmeticShiftCancellation.cross_model G C R(syntax_bound Q)(syntax_table Q)Zero A base(pi V W)s raw(original_model _ _ mq)shifted old).
 assert(run:derives G(rd Q n base h(pi L H)))by(eapply ArithmeticFactTransport.transport;[|exact read];eqs).
 assert(act:wit G Shift[Zero;base;pi V W])by(exists C,R;split;assumption).
 eapply(ArithmeticFusedSelectedResultShiftRead.normal_image G Q P n D base h(pi L H)result_sort(pi V W)_ mq(ArithmeticTypedSourceTransfer.joint _ _ mp)well run normal act).
 intros J f m image;rewrite !ArithmeticBinaryConstructors.binary_rename in image.
 pose proof(m _ after)as second;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in second.
 exact(from_image J(rename_parameters f Q)(rename_parameters f P)(rename_parameters f Y)(rn f n)(rn f D)(rn f U)(rn f g)(rn f q)(rn f L)(rn f H)(rn f V)(rn f W)
 (rn f a)(rn f i)(rn f b)(rn f j)(rn f c)(rn f x)(rn f d)(rn f y)ltac:(re(m _ mq)conditions_rename)ltac:(re(m _ mp)conditions_rename)ltac:(re(m _ my)ArithmeticTypedSourceTransfer.models_rename)
 ltac:(re(m _ sd)ArithmeticWorkerBodyLabelledLambda.sorted_rename)ltac:(re(m _ nd)ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(re(m _ before)ArithmeticRankedLookupInterfaces.grades_ren)second image).
Qed.
Theorem at_calls G X Y n D f a x T o outer V W c i b j base
 (M:derives G(ready X))(N:derives G(models Y))(parent:derives G(orig X n D(app f a)x T outer))(child:derives G(orig X n D f a(pi(outer 0)(outer 1))o))
 (shape:derives G(Eq(o 1)(pi V W)))(independent:wit G Shift[Zero;base;o 1])
 (nested:derives G(ranks Y(Succ n)(xt D(o 0))V W c i b j)):derives G(And(Eq(outer 3)i)(Eq(outer 5)j)).
Proof.
 pose(Q:=obs X);pose(mq:=and_left _ _ _ M);pose(src:=and_left _ _ _ (and_right _ _ _ child)).
 pose(parent0:=and_left _ _ _ parent);pose(child0:=and_left _ _ _ child).
 assert(typed:derives G(ty Q n D f(pi(o 0)(o 1))))by get src.
 eapply(ArithmeticFusedPathDeclarationProductSource.normals G Q n D f(o 0)(o 1)_ mq typed);intros J k P m mp nu nb.
 pose proof(m _ shape)as eq0;cbn [rename_formula] in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 pose(cop:=wm _ _ _ _ _ m independent);cbn [map rename_term] in cop;destruct cop as [C [R [mr shift]]].
 assert(sh:wit J Shift[Zero;rn k base;pi(rn k V)(rn k W)])by(exists C,R;split;[exact mr|eapply ArithmeticFactTransport.transport;[|exact shift];eqs]).
 pose proof(m _ src)as s;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticBinaryConstructors.binary_rename in s.
 pose proof(m _ child0)as h;rewrite ArithmeticApplicationGradeDecoration.typed_ren,ArithmeticBinaryConstructors.binary_rename in h.
 pose proof(m _ parent0)as p;rewrite ArithmeticApplicationGradeDecoration.typed_ren in p.
 pose proof(m _ nested)as z;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in z.
 refine(compare J(rename_parameters k Q)P(rename_parameters k Y)(rn k n)(rn k D)(rn k(o 0))(rn k(o 2))(rn k(o 3))(rn k(outer 0))(rn k(outer 1))(rn k V)(rn k W)
 (rn k(outer 2))(rn k(outer 3))(rn k(outer 4))(rn k(outer 5))(rn k c)(rn k i)(rn k b)(rn k j)(rn k base)(rn k(o 6))(rn k(o 7))(rn k a)(sort(rn k(o 4)))
 ltac:(re(m _ mq)conditions_rename)mp ltac:(re(m _ N)ArithmeticTypedSourceTransfer.models_rename) _ nu _ _ z _ _ _ sh).
 - apply and_intro;get s.
 - eapply ArithmeticFactTransport.transport;[|exact nb];eqs.
 - get p.
 - get s.
 - assert(r:derives J(fact(syntax_table(rename_parameters k Q))(Succ(syntax_bound(rename_parameters k Q)))Substitute[Zero;rn k a;rn k(o 1);rn k(o 6)]))by get s.
   eapply ArithmeticFactTransport.transport;[|exact r];eqs.
 - get s.
Qed.
End ArithmeticFusedSelectedResultIndependent.
Print Assumptions ArithmeticFusedSelectedResultIndependent.at_calls.
