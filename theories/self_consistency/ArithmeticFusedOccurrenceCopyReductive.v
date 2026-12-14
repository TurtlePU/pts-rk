(** A selected source application may receive a reducer obtained by
    substitution inside an original typed lambda. Read that lambda's
    classifier directly through the copy and the real recursive operator
    pass, using the old lexical guard at the selected argument's grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax
 ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticLiftedPassStorage ArithmeticSelectedStampProgram
 ArithmeticOccurrenceBinderAction ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticLambdaCallOrigin ArithmeticLambdaGradeDecoration ArithmeticOriginalApplicationOccurrences ArithmeticFreshProductGrades ArithmeticTypedOffsetPrefix
 ArithmeticFusedSymbolicApplicationGrade ArithmeticFusedZeroApplication ArithmeticTypedEnvironmentSyntax
 ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopySweepRead
 ArithmeticFusedOccurrenceCopyRetained ArithmeticFusedOccurrenceCopySweep ArithmeticOffsetSubstitutionSetup
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyReductive.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedOccurrenceCopySweepCode.ArithmeticFusedOccurrenceCopySweepCode.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation sel p m k t l g:=(ArithmeticSelectedStampProgram.selected (p 9)(guard p)m k t l g).
Local Abbreviation scope p n x:=(ArithmeticCheckerFacts.fact (p 3)(Succ(p 1)) Scope [n;x]).
Local Abbreviation part:=ArithmeticUniformLambdaView.parts. Local Abbreviation label:=ArithmeticLambdaGradeDecoration.marked.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation sx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation dec:=ArithmeticFusedOccurrenceCopySweep.decorated.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation frm:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Ltac get H:=first[exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Lemma label_ren X N D A t cv i j al ah bl bh f:rename_formula f(label X N D A t cv i j al ah bl bh)=
 label (sx f X)(rn f N)(rn f D)(rn f A)(rn f t)(rn f cv)(rn f i)(rn f j)(rn f al)(rn f ah)(rn f bl)(rn f bh).
Proof. unfold label;cbn [rename_formula];rewrite !ArithmeticSelectedStampWitness.payload_ren,!ArithmeticBinaryConstructors.binary_rename;unfold bind;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Definition binder G box k x l A t cv i al bl u a (M:derives G(cm box))
 (C:derives G(move box k x l (lam A t)(bind cv i al bl)u a)):derives G(ArithmeticTypedEnvironmentSyntax.lambda u).
Proof.
 eapply (ArithmeticOccurrenceBinderAction.children G box k x l A t al bl cv i u a);[exact M|exact C|].
 intros K f B v l0 r0 shifted mv raw tags actions;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename;eapply ArithmeticFusedZeroApplication.lambda_at;apply symmetry;exact raw.
Qed.
Theorem follow G X w p box d n x l g h N D A t cv i j al ah bl bh k depth m u a B v b
 e m' z al' bl' ag' bg' dom' fh fb
 (T:derives G(ready X))(W:derives G(models w))(P:derives G(models p))(M:derives G(cm box))
 (old:derives G(label X N D A t cv i j al ah bl bh))(arg:derives G(row w d n x l g h))(sc:derives G(scope w n x))
 (action:derives G(move box k x l (lam A t)(bind cv i al bl)u a))
 (selected:derives G(sel w depth k (lam A t)(bind cv i al bl)g))
 (pass:derives G(keeps p m u a (lam B v)b))(after:derives G(part p e m' B v b z al' bl' ag' bg' dom' fh fb)):
 derives G(And(Eq i dom')(Eq j bg')).
Proof.
 pose (seen:=imp_elim _ _ _ pass (binder _ _ _ _ _ _ _ _ _ _ _ _ _ M action)).
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch language G true (options p)u a m (lam B v)b);[exact seen|].
 intros K f s mv bounds observations.
 change (derives K (both(options(rs f p))(rn f u)(rn f a)(rn f m)(rn f(lam B v))(rn f b)s)) in observations;rewrite ArithmeticBinaryConstructors.binary_rename in observations.
 pose proof (mv _ W) as ww;rewrite ArithmeticUniformStampObservers.models_ren in ww.
 pose proof (mv _ P) as pp;rewrite ArithmeticUniformStampObservers.models_ren in pp.
 pose proof (mv _ T) as tt;rewrite ArithmeticSelectedStampLeaves.ready_ren in tt.
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose proof (mv _ old) as oo;rewrite label_ren in oo.
 pose proof (mv _ arg) as xx;rewrite ArithmeticUniformStampObservers.row_ren in xx.
 pose proof (mv _ sc) as sc0;rewrite ArithmeticCheckerFacts.fact_rename in sc0.
 pose proof (mv _ action) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename in cp;unfold bind in cp;rewrite !ArithmeticCallSyntax.pair_rename in cp.
 pose proof (mv _ selected) as ss;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren,ArithmeticBinaryConstructors.binary_rename in ss;unfold bind in ss;rewrite !ArithmeticCallSyntax.pair_rename in ss.
 pose proof (mv _ after) as zz;rewrite ArithmeticUniformLambdaView.parts_ren in zz.
 pose (entry:=ArithmeticFusedOccurrenceCopyRetained.copied K (sx f X)(rs f w)(rs f p)(rs f box)
 (rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(rn f N)(rn f D)(rn f A)(rn f t)(rn f cv)(rn f i)(rn f j)(rn f al)(rn f ah)(rn f bl)(rn f bh)
 (rn f k)(rn f depth)(rn f m)(rn f u)(rn f a)(s 0)(s 1)s 2 tt ww pp mm oo xx sc0 cp ss (and_left _ _ _ observations)).
 pose (exit:=ArithmeticFusedOccurrenceCopySweepRead.reading K (rs f p)(rs f p)(rn f m)(rn f B)(rn f v)(rn f b)(s 0)(s 1)s 9
 (rn f e)(rn f m')(rn f z)(rn f al')(rn f bl')(rn f ag')(rn f bg')(rn f dom')(rn f fh)(rn f fb)pp pp (and_right _ _ _ observations) zz).
 cbn [rename_formula];apply and_intro;eapply transitivity;[get entry|get exit|get entry|get exit].
Qed.
Theorem at_site G X w p q cb box original ap s r d old A P
 k E c t F source U V al ah bl bh repl mark cap n x l g h cut depth
 (T:derives G(ready X))(W:derives G(models w))(M:derives G(cm box))(C:derives G(cm cb))
 (origin:derives G(ArithmeticLambdaCallOrigin.origin X ap source U V al ah bl bh))
 (prefix:derives G(ArithmeticTypedOffsetPrefix.state (ArithmeticSelectedStampWitness.prefixes X)(Succ(ap 0))(ArithmeticFreshProductGrades.ctx ap) k E))
 (original_app:derives G(ArithmeticOriginalApplicationOccurrences.origin X (Add(Succ(ap 0))k) E (var c)t F original))
 (arg:derives G(row w cap n x l g h))(sc:derives G(scope w n x))
 (copied:derives G(move box cut x l (lam(ap 2)source)(bind(ap 5)(ap 7)al bl)repl mark))
 (selected:derives G(sel w depth cut (lam(ap 2)source)(bind(ap 5)(ap 7)al bl)g))
 (input:derives G(move cb k repl mark (app(var c)t)(stamp(original 5)(original 10)(original 12))
  (app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))))
 (S:site G(dec A)p q d(op old)s(r 9))(step:derives G(call(dec A)p d old s r))(F0:frm G p old s d r P):
 derives G(ArithmeticUniformSweepBetaSource.align s r).
Proof.
 pose (pd:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F0).
 pose (seen:=and_left _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ step)).
 pose (graphs:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose (same:=ArithmeticFusedSymbolicApplicationGrade.first G X ap p s r cb (ArithmeticLiftedPassStorage.fields p)(s 1)old k E c t F source U V al ah bl bh original repl mark
 T C ltac:(get graphs) origin prefix original_app input seen ltac:(get pd)(snd(ArithmeticUniformSweepSite.checked S))).
 assert (action:derives G(move box cut x l (lam(ap 2)source)(bind(ap 5)(ap 7)al bl)(s 2)(s 4))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact copied]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact copied]];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;get same]. }
 pose (pass:=and_left _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs _ _ _ _ _ _ _ step)).
 pose (score:=follow G X w p box cap n x l g h (ap 0)(ap 1)(ap 2)source(ap 5)(ap 7)(ap 9)al ah bl bh cut depth(s 1)(s 2)(s 4)(r 2)(r 3)(r 4)
 d(s 1)(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16) T W pd M (and_right _ _ _ origin) arg sc action selected pass (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F0)).
 apply and_intro;eapply transitivity;[get same|get score|get same|get score].
Qed.
End ArithmeticFusedOccurrenceCopyReductive.
Print Assumptions ArithmeticFusedOccurrenceCopyReductive.at_site.
