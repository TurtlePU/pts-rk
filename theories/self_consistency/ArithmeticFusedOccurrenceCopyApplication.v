(** When the selected original callee has an application body, choose its
    body stamp at the original typing rule. The same stamp initializes both
    child histories in the contractum of the generated beta firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticCallSyntax ArithmeticRankedRedexProgram ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSelectedDeclarationHead ArithmeticSelectedStampTyping ArithmeticSelectedStampSynthesis ArithmeticSelectedStampInduction
 ArithmeticInductionSyntax ArithmeticDomainDeductions ArithmeticRankStampWitness ArithmeticRankedSubstitutionFrame ArithmeticLambdaGradeDecoration
 ArithmeticTypedContractumStamps ArithmeticOriginalApplicationBody ArithmeticOriginalApplicationOccurrences ArithmeticLambdaClassifierComponents
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticFusedOccurrenceCopySelected
 ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps
 ArithmeticOccurrenceCopyDescent ArithmeticApplicationOccurrenceReturn ArithmeticApplicationOccurrenceRoutes
 ArithmeticOccurrenceApplicationImages ArithmeticFusedSymbolicSelectedFire ArithmeticSelectedStampBranches
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticTypingShiftSetup ArithmeticSourceStageSelection.
Module ArithmeticFusedOccurrenceCopyApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation env:=(binary GExtend). Local Abbreviation app:=(binary TApp).
Local Abbreviation label:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier. Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width. Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation inp X S1:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation ty:=ArithmeticLambdaGradeDecoration.typed. Local Abbreviation mk:=ArithmeticLambdaGradeDecoration.marked.
Local Abbreviation site:=ArithmeticApplicationOccurrenceReturn.at_site.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let u:=constr:(and_right _ _ _ H) in field u].

Definition body_mark (a:fs):=label (a 5)(a 10)(a 12).
Lemma body_mark_ren s f:rn f (body_mark s)=body_mark (rs f s).
Proof. unfold body_mark,label;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.

Theorem choose G X S1 n D A fn x C sc g ca i cb j Z
 (M:derives G (ready X))(I:derives G (inp X S1))(T:derives G (ty X n D A (app fn x) C sc g ca i cb j))
 (go:forall K f a l h,ext G K f->derives K (orig (ren f X)(Succ(rn f n))(env(rn f D)(rn f A))(rn f fn)(rn f x)(rn f C)a)->
 derives K (mk (ren f X)(rn f n)(rn f D)(rn f A)(app(rn f fn)(rn f x))(rn f g)(rn f i)(rn f j)l h (body_mark a) Zero)->
 derives K (rename_formula f Z)):derives G Z.
Proof.
 pose (source:=and_right _ _ _ (and_right _ _ _ T));pose (parts:=and_left _ _ _ source).
 assert (ann:derives G (output X n D A Zero)).
 { eapply (ArithmeticSelectedStampTyping.top _ X (Succ A) n D A ca);[|apply reflexive|field parts|field parts].
   unfold ArithmeticSelectedStampInduction.prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under.
   exact (ArithmeticDomainDeductions.fresh_all G _ (ArithmeticSelectedStampSynthesis.rows G X S1 M I)). }
 eapply open_output;[exact ann|];intros J f m l h annotation.
 pose proof (m _ T) as t0;rewrite ArithmeticLambdaGradeDecoration.typed_ren,ArithmeticBinaryConstructors.binary_rename in t0.
 pose proof (m _ M) as m0;rewrite ArithmeticSelectedStampLeaves.ready_ren in m0.
 pose proof (m _ I) as i0;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in i0.
 pose (terms:=and_right _ _ _ (and_right _ _ _ t0)).
 eapply (ArithmeticOriginalApplicationOccurrences.original J (ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S1)
  (Succ(rn f n))(env(rn f D)(rn f A))(rn f fn)(rn f x)(rn f C));[exact m0|exact i0|field terms|field terms|].
 intros K z a mv data;rewrite ArithmeticBinaryConstructors.binary_rename in data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (mv _ t0) as t1;rewrite ArithmeticLambdaGradeDecoration.typed_ren,ArithmeticBinaryConstructors.binary_rename in t1.
 pose proof (mv _ annotation) as a1;rewrite payload_ren in a1.
 pose proof (mv _ m0) as m1;rewrite ArithmeticSelectedStampLeaves.ready_ren in m1.
 pose proof (mv _ i0) as i1;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in i1.
 pose (f1:=fun i0=>z(f i0)).
 assert (grade:derives K (Eq (a 5)(rn z(rn f j)))).
 { eapply (ArithmeticOriginalApplicationBody.grade _ _ _ _ _ _ _ a (rn z(rn f cb)));[exact m1|exact data|].
   apply or_left,and_intro;pose (cmp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ t1)));field cmp. }
 assert (body:derives K (payload (ren z(ren f X))(Succ(rn z(rn f n)))(env (rn z(rn f D))(rn z(rn f A)))
  (app (rn z(rn f fn))(rn z(rn f x)))(rn z(rn f j))(body_mark a) Zero)).
 { eapply (ArithmeticOriginalApplicationBody.payload_equal _ _ _ _ _ _ (a 5));[apply eq_reflexivity|exact grade|].
   pose (mr:=and_right _ _ _ (and_right _ _ _ data));field mr. }
 pose (labelled:=ArithmeticLambdaGradeDecoration.label _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 i1 t1 a1 body).
 eapply (go K f1 a (rn z l)(rn z h)(ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv));unfold f1.
 - cbn [rename_term] in data;rewrite ren_comp,!rename_term_comp in data;exact data.
 - rewrite ren_comp,!rename_term_comp in labelled;exact labelled.
Qed.

Definition site_word z e h:=append (width z) Zero Zero Zero e h.
Theorem receive G X fp z H n D A fn x C o e h u tag Z
 (supply:derives G (funds fp z H))(room:derives G (Le (carrier(obs X)) z))(clock:derives G (Le (Succ Zero) H))
 (cm:derives G (models (box fp)))(src:derives G (orig X (Succ n)(env D A)fn x C o))
 (copy:derives G (move (box fp) Zero e h (app fn x)(body_mark o)u tag))
 (go:forall K f y b v c,ext G K f->derives K (Eq (rn f u)(app y v))->derives K (Eq (rn f tag)(label (rn f(o 5))b c))->
 derives K (site (ren f X)(rs f fp)(rn f z)(Succ Zero)(site_word (rn f z)(rn f e)(rn f h))
 (Succ(rn f n))(env (rn f D)(rn f A))(rn f fn)(rn f x)(rn f C)(rs f o)(rn f n)y b v c)->derives K (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticOccurrenceApplicationImages.shapes G (box fp) Zero e h fn x (o 10)(o 12)(o 5)u tag);
 [exact cm|exact copy|].
 intros K f y v b c mv raw labs.
 pose proof (mv _ supply) as ff;rewrite ArithmeticFusedSymbolicSelectedFire.funds_ren in ff.
 pose proof (mv _ cm) as cc;rewrite ArithmeticOccurrenceCopyDescent.models_ren in cc.
 pose proof (mv _ src) as ss;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in ss.
 pose proof (mv _ copy) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename,body_mark_ren in cp.
 pose (cp0:=ArithmeticOccurrenceApplicationImages.transport K (box(rs f fp)) Zero (rn f e)(rn f h)
   (app(rn f fn)(rn f x))(body_mark(rs f o))(rn f u)(rn f tag) _ _ _ (eq_reflexivity K _) raw labs cp).
 apply (go K f y b v c mv raw labs).
 eapply (ArithmeticApplicationOccurrenceReturn.copied _ _ _ _ (rn f H) Zero Zero _ _ _ _ _ _ _ _ _ _ _ Zero (rn f e)(rn f h)).
 - exact ff.
 - exact (mv _ clock).
 - exact cc.
 - eapply ArithmeticApplicationOccurrenceReturn.first;[exact ff|pose proof (mv _ room) as rr;cbn [rename_formula] in rr;unfold carrier in rr;rewrite ArithmeticRankedSubstitutionFrame.carrier_rename in rr;exact rr|exact ss].
 - exact cp0.
Qed.
End ArithmeticFusedOccurrenceCopyApplication.
Print Assumptions ArithmeticFusedOccurrenceCopyApplication.choose.
Print Assumptions ArithmeticFusedOccurrenceCopyApplication.receive.
