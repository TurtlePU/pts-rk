(** Start the paired descent with the two original residual sweep
    observations. Their first raw digits are identified with the actual
    substitution receipts stored at the captured return. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRows ArithmeticGuardedArgumentEndpoint ArithmeticCapturedArgumentEndpoint
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticFusedSymbolicRecursivePair ArithmeticFusedSymbolicRecursiveBinder ArithmeticFusedSymbolicRecursiveTyping
 ArithmeticLiftedPassAgreementEffects ArithmeticFusedSymbolicPlateauSweep ArithmeticCapturedLowerEntry ArithmeticTypingRowDescent ArithmeticDomainSyntax ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticNormalHistorySyntax.
Module ArithmeticFusedSymbolicRecursiveSeed.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell. Local Abbreviation pair:=ArithmeticFusedSymbolicRecursivePair.pair.
Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation xt:=(binary GExtend).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Lemma pass_comp G p f g (h:derives G (frm (ren g (ren f p)))):derives G (frm (ren (fun i=>g (f i)) p)).
Proof. unfold frm,ren in *;repeat rewrite ArithmeticEquality.rename_term_comp in h;exact h. Qed.
Definition one G Q pass n U t x h u r L X (m:derives G (conditions Q))(mp:derives G (frm pass))
 (a:derives G (row Q n Zero U t x h u))(seen:derives G (next pass n t U L r u))
 (use:forall J f K,mv G J f->derives J (cell (rename_parameters f Q)(ren f pass)(rn f n) Zero (rn f U)(rn f t)(rn f x)(rn f h)(rn f u)(rn f r) K)->
 derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticGuardedArgumentEndpoint.open_next;[exact seen|]. intros J f y m0 value.
 pose proof (m0 _ a) as rw;rewrite ArithmeticCapturedBinderRows.row_ren in rw. pose proof (m0 _ m) as mm;rewrite conditions_rename in mm.
 pose proof (m0 _ mp) as fp;rewrite ArithmeticParallelPassObservation.frame_rename in fp.
 pose (eq:=ArithmeticLiftedPassAgreementEffects.raw J (rn f (pass 2))(rn f (pass 1)) _ _ (rn f U)(rn f t)y (rn f x)
 (and_left _ _ _ fp)(original_model _ _ mm)(and_left _ _ _ (and_right _ _ _ value))(and_left _ _ _ rw)).
 eapply (ArithmeticCapturedArgumentEndpoint.open_path J (ren f pass)(rn f n)y(rn f u)(rn f r));[exact (and_right _ _ _ (and_right _ _ _ value))|].
 intros K g c m1 history;rewrite ArithmeticDomainSyntax.rename_formula_comp;pose (fg:=fun i=>g(f i)).
 eapply (use K fg c (ArithmeticSourceStageSelection.compose _ _ _ _ _ m0 m1));apply and_intro.
 - pose proof (m1 _ fp) as fs;rewrite ArithmeticParallelPassObservation.frame_rename in fs;exact (pass_comp _ _ _ _ fs).
 - apply and_intro;[pose proof (m1 _ rw) as rw1;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp in rw1;
   repeat rewrite ArithmeticEquality.rename_term_comp in rw1;exact rw1|].
   pose proof (m1 _ eq) as initial;cbn [rename_formula] in initial;rewrite ArithmeticEquality.rename_term_comp in initial.
   apply (ArithmeticFusedSymbolicPlateauSweep.rename_history K (ren fg pass)(rn fg n)(rn g y)(rn fg x)(rn fg u)(rn fg u)(rn fg r)c);
   [exact initial|apply eq_reflexivity|unfold ren in history;repeat rewrite ArithmeticEquality.rename_term_comp in history;exact history].
Qed.
Definition two G Q p q n U t T x h u y j z r L C X (m:derives G (conditions Q))(mp:derives G (frm p))(mq:derives G (frm q))
 (a:derives G (row Q n Zero U t x h u))(b:derives G (row Q n Zero U T y j z))
 (st:derives G (next p n t U L r u))(ct:derives G (next q n T U C r z))
 (use:forall J f H K,mv G J f->derives J (pair (rename_parameters f Q)(ren f p)(ren f q)(rn f n) Zero (rn f U)(rn f t)(rn f T)
 (rn f x)(rn f h)(rn f u)(rn f y)(rn f j)(rn f z)(rn f r) H K)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (one _ _ _ _ _ _ _ _ _ _ _ _ m mp a st);intros J f H m0 term.
 pose proof (m0 _ m) as mm;rewrite conditions_rename in mm. pose proof (m0 _ mq) as fm;rewrite ArithmeticParallelPassObservation.frame_rename in fm.
 pose proof (m0 _ b) as rw;rewrite ArithmeticCapturedBinderRows.row_ren in rw. pose proof (m0 _ ct) as src0;rewrite ArithmeticTypedSourceParallelContractum.next_rename in src0.
 eapply (one _ _ _ _ _ _ _ _ _ _ _ _ mm fm rw src0);intros K g D m1 ty.
 pose proof (m1 _ term) as term1;rewrite ArithmeticFusedSymbolicRecursiveBinder.cell_ren,ArithmeticCapturedBetaEndpoint.model_comp in term1.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in ty;unfold cell,ren in term1,ty;repeat rewrite ArithmeticEquality.rename_term_comp in term1;
 repeat rewrite ArithmeticEquality.rename_term_comp in ty. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun i=>g(f i));eapply (use K fg (rn g H)D (ArithmeticSourceStageSelection.compose _ _ _ _ _ m0 m1));apply and_intro.
 - apply and_intro;[exact (pass_comp _ _ _ _ (and_left _ _ _ term1))|exact (and_right _ _ _ term1)].
 - apply and_intro;[exact (pass_comp _ _ _ _ (and_left _ _ _ ty))|exact (and_right _ _ _ ty)].
Qed.
Definition captured G Q p q (s:nat->term) t x h y j r L C X (m:derives G (conditions Q))(mp:derives G (frm p))(mq:derives G (frm q))
 (old:derives G (ArithmeticCapturedLowerEntry.row Q s t x h y j))(st:derives G (next p (s 0)t(s 2)L r(s 5)))
 (ct:derives G (next q (s 0)(s 4)(s 2)C r(s 6)))
 (use:forall J f H K,mv G J f->derives J (src (rename_parameters f Q)(low (rename_parameters f Q))(Succ(rn f(s 0)))(xt(rn f(s 1))(rn f(s 3)))(rn f t)(rn f(s 4)))->
 derives J (pair (rename_parameters f Q)(ren f p)(ren f q)(rn f(s 0)) Zero (rn f(s 2))(rn f t)(rn f(s 4))
 (rn f x)(rn f h)(rn f(s 5))(rn f y)(rn f j)(rn f(s 6))(rn f r) H K)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (two G Q p q (s 0)(s 2)t(s 4)x h(s 5)y j(s 6)r L C X);[exact m|exact mp|exact mq|field old|field old|exact st|exact ct|]. intros J f H K move got.
 pose proof (move _ old) as rw;rewrite ArithmeticCapturedLowerEntry.row_ren in rw. pose proof (move _ m) as mm;rewrite conditions_rename in mm.
 apply (use J f H K move);[eapply ArithmeticFusedSymbolicRecursiveTyping.initial;[exact mm|field rw]|exact got].
Qed.
End ArithmeticFusedSymbolicRecursiveSeed.
Print Assumptions ArithmeticFusedSymbolicRecursiveSeed.captured.
