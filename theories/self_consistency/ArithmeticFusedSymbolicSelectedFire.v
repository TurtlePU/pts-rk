(** Trace the first nested contraction on the original selected
    variable-headed application. One genuine sweep consumes the copied
    argument, and the remainder starts at the copy of the callee body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteObservers
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction
 ArithmeticRetainedRouteSyntax ArithmeticTypedVariableRoute ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedSymbolicSelectedCopy ArithmeticFusedSymbolicFirstSweep ArithmeticFusedSymbolicImmediateBeta.
Module ArithmeticFusedSymbolicSelectedFire.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live. Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation table:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation row:=ArithmeticRankedRedexCases.entry.
Local Abbreviation effect:=ArithmeticFusedSymbolicImmediateBeta.effect. Local Abbreviation image:=ArithmeticFusedSymbolicSelectedCopy.image.
Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation copies:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Definition aux (p:fs) z H i:=match i with 12=>z|13=>H|_=>p i end.
Lemma funds_ren p z H f:rename_formula f (funds p z H)=funds (ren f p)(rn f z)(rn f H).
Proof. exact (ArithmeticFusedSymbolicFirstSweep.paid_ren (aux p z H) f). Qed.
Definition event (p:fs) z n body r x xl k m u a y b v c:=And (effect (pass p)n body r x xl y b v c)(live p z k Zero n y b m u a).
Lemma event_ren p z n body r x xl k m u a y b v c f:rename_formula f (event p z n body r x xl k m u a y b v c)=
 event (ren f p)(rn f z)(rn f n)(rn f body)(rn f r)(rn f x)(rn f xl)(rn f k)(rn f m)(rn f u)(rn f a)(rn f y)(rn f b)(rn f v)(rn f c).
Proof. unfold event;cbn [rename_formula];rewrite ArithmeticFusedSymbolicImmediateBeta.effect_ren,ArithmeticOccurrenceRouteLive.live_ren;reflexivity. Qed.
Lemma event_comp p f g z n body r x xl k m u a y b v c:event (ren g (ren f p)) z n body r x xl k m u a y b v c=
 event (ren (fun j=>g(f j)) p) z n body r x xl k m u a y b v c.
Proof. unfold event,effect,ArithmeticLiftedPassConstructors.seen,cp,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,
 pass,box,live,ArithmeticOccurrenceRoutes.ArithmeticOccurrenceRoutes.track,ren;rewrite !rename_term_comp;reflexivity. Qed.
Definition replay G p P z H k n dn A body g i l r grade flag x xl outer m u a F
 (supply:derives G (funds p z H))(cost:derives G (Le(Succ k) H))(mp:derives G (model P))(mq:derives G (table(pass p)))
 (cap:derives G (row P Zero dn (lam A body)(bind g i l r)grade flag))
 (route:derives G (live p z (Succ k) Zero n (app(lam A body)x)(mark outer (bind g i l r)xl)m u a))
 (go:forall J f y b v c,ext G J f->derives J (event (ren f p)(rn f z)(rn f n)(rn f body)(rn f r)(rn f x)(rn f xl)(rn f k)(rn f m)(rn f u)(rn f a)y b v c)->derives J (rename_formula f F)):derives G F.
Proof.
 eapply (ArithmeticFusedSymbolicFirstSweep.unroll G p z H k n _ _ m u a);[exact supply|exact cost|exact route|].
 intros J f y b mv step rest;rewrite !binary_rename in step;unfold mark,bind in step;rewrite !ArithmeticCallSyntax.pair_rename in step.
 pose proof (mv _ cap) as cc;unfold row,bind in cc;rewrite ArithmeticRankedRedexProgram.fact_rename,binary_rename,!ArithmeticCallSyntax.pair_rename in cc.
 pose proof (mv _ mq) as mm;unfold table in mm;rewrite ArithmeticLiftedPassProgram.model_ren in mm.
 eapply (ArithmeticFusedSymbolicImmediateBeta.first J (ren f P)(pass(ren f p))(rn f dn)(rn f n)(rn f A)(rn f body)
 (rn f g)(rn f i)(rn f l)(rn f r)(rn f grade)(rn f flag)(rn f x)(rn f xl)(rn f outer)y b);
 [exact (ArithmeticRankedOccurrenceInduction.lift_model G P J f mv mp)|exact mm|exact cc|exact step|].
 intros K h v c mh hit;pose proof (mh _ rest) as rem;rewrite ArithmeticOccurrenceRouteLive.live_ren in rem.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose (fh:=fun i=>h(f i)).
 eapply (go K fh (rn h y)(rn h b)v c (ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ mv mh)).
 rewrite <-event_comp;unfold event;apply and_intro.
 - unfold effect,ArithmeticLiftedPassConstructors.seen,cp,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,box,pass,ren in hit|-*;
   unfold fh;rewrite !rename_term_comp in hit;rewrite !rename_term_comp;exact hit.
 - unfold live,ArithmeticOccurrenceRoutes.ArithmeticOccurrenceRoutes.track,ren in rem|-*;
   unfold fh;rewrite !rename_term_comp in rem;rewrite !rename_term_comp;exact rem.
Qed.
Definition joined (p K:fs) cut U e x xl j t tag z n body r k m u a x0 b0 y b v c:=
 And (image K cut U e x xl j t tag x0 b0)(event p z n body r x0 b0 k m u a y b v c).
Theorem from_copy G p P K z H k n dn A body g i l r grade flag cut name x cl xl outer t tag m u a F
 (supply:derives G (funds p z H))(cost:derives G (Le(Succ k) H))(mp:derives G (model P))(mq:derives G (table(pass p)))
 (cap:derives G (row P Zero dn (lam A body)(bind g i l r)grade flag))(mc:derives G (copies K))(idx:derives G (num K name cut))
 (copy:derives G (cp K cut(lam A body)(bind g i l r)(app(var name)x)(mark outer cl xl)t tag))
 (route:derives G (live p z (Succ k) Zero n t tag m u a))
 (go:forall J f x0 b0 y b v c,ext G J f->derives J (joined (ren f p)(ren f K)(rn f cut)(rn f (lam A body))(rn f (bind g i l r))
 (rn f x)(rn f xl)(rn f outer)(rn f t)(rn f tag)(rn f z)(rn f n)(rn f body)(rn f r)(rn f k)(rn f m)(rn f u)(rn f a)x0 b0 y b v c)->
 derives J (rename_formula f F)):derives G F.
Proof.
 eapply (ArithmeticFusedSymbolicSelectedCopy.application G K cut name (lam A body)(bind g i l r)x cl xl outer t tag);[exact mc|exact idx|exact copy|].
 intros J f x0 b0 mv im;pose proof (mv _ cap) as cc;unfold row,bind in cc;rewrite ArithmeticRankedRedexProgram.fact_rename,binary_rename,!ArithmeticCallSyntax.pair_rename in cc.
 pose proof (mv _ mq) as mm;unfold table in mm;rewrite ArithmeticLiftedPassProgram.model_ren in mm.
 pose proof (mv _ supply) as sup;rewrite funds_ren in sup.
 pose proof (mv _ route) as tr;rewrite ArithmeticOccurrenceRouteLive.live_ren in tr.
 pose proof (and_left _ _ _ im) as raw;rewrite binary_rename in raw.
 pose proof (and_left _ _ _ (and_right _ _ _ im)) as lab;unfold bind in lab;rewrite !ArithmeticCallSyntax.pair_rename in lab.
 eapply (replay J (ren f p)(ren f P)(rn f z)(rn f H)(rn f k)(rn f n)(rn f dn)(rn f A)(rn f body)(rn f g)(rn f i)
  (rn f l)(rn f r)(rn f grade)(rn f flag)x0 b0 (rn f outer)(rn f m)(rn f u)(rn f a));
 [exact sup|exact (mv _ cost)|exact (ArithmeticRankedOccurrenceInduction.lift_model G P J f mv mp)|exact mm|exact cc|
 eapply ArithmeticTypedVariableRoute.change_source;[apply eq_reflexivity|exact raw|exact lab|exact tr]|].
 intros I h y b v c mh data;pose (fh:=fun j=>h(f j)).
 pose proof (mh _ im) as ii;rewrite ArithmeticFusedSymbolicSelectedCopy.image_ren in ii.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go I fh (rn h x0)(rn h b0)y b v c (ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ mv mh));unfold joined;apply and_intro.
 - unfold image,cp,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,fh,ren in ii|-*;rewrite !rename_term_comp in ii;exact ii.
 - rewrite event_comp in data;unfold fh;rewrite !rename_term_comp in data;exact data.
Qed.
End ArithmeticFusedSymbolicSelectedFire.
Print Assumptions ArithmeticFusedSymbolicSelectedFire.from_copy.
