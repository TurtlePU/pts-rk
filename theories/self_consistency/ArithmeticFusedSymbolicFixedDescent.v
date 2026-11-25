(** A retained lambda and its classifier descend in the original two
    pass observers at every cutoff. Source and readback indices strictly
    decrease while both finite model codes stay fixed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFactTransport
 ArithmeticFusedSymbolicRecursivePair ArithmeticFusedSymbolicFixedCell ArithmeticShiftFunctionality ArithmeticTypingRowDescent ArithmeticFusedSymbolicRecursiveBinder ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypedSourcePackets ArithmeticNormalHistorySyntax
 ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax.
Module ArithmeticFusedSymbolicFixedDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell. Local Abbreviation children:=ArithmeticFusedSymbolicRecursiveBinder.children.
Local Abbreviation pair:=ArithmeticFusedSymbolicRecursivePair.pair. Local Abbreviation fork:=ArithmeticFusedSymbolicRecursivePair.fork.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Lemma cells_comp Q p f g n k U t x h u r H:cell Q (ren g (ren f p))n k U t x h u r H=cell Q (ren (fun i=>g(f i))p)n k U t x h u r H.
Proof. unfold cell;rewrite ArithmeticFusedSymbolicFixedCell.frame_comp;unfold ren;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma children_comp Q p f g mode n k U A b x h u r a L H:children Q (ren g (ren f p))mode n k U A b x h u r a L H=
 children Q (ren (fun i=>g(f i))p)mode n k U A b x h u r a L H.
Proof. unfold children;rewrite !cells_comp;reflexivity. Qed.
Lemma fork_comp Q p q f g n k U a b x h u y j z r a0 b0 L H:fork Q (ren g (ren f p))(ren g (ren f q))n k U a b x h u y j z r a0 b0 L H=
 fork Q (ren (fun i=>g(f i))p)(ren (fun i=>g(f i))q)n k U a b x h u y j z r a0 b0 L H.
Proof. unfold fork,pair;rewrite !cells_comp;reflexivity. Qed.
Definition project G Q left right n k U t T A b B x h u y j z r L C X (mq:derives G (conditions Q))
 (tr:derives G (pair Q left right n k U t T x h u y j z r L C))(st:derives G (Eq t (lam A b)))(ct:derives G (Eq T (pi A B)))
 (use:forall J f p q H K,mv G J f->derives J (fork (rename_parameters f Q)(ren f left)(ren f right) (rn f n)(rn f k)(rn f U)(rn f b)(rn f B)
 (rn f x)(rn f h)(rn f u)(rn f y)(rn f j)(rn f z)(rn f r)p q H K)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticFusedSymbolicFixedCell.descend G Q left true n k U t A b x h u r L X mq (and_left _ _ _ tr) st).
 intros J f p ld H m a. pose proof (m _ mq) as mm;rewrite conditions_rename in mm.
 pose proof (m _ tr) as v;rewrite ArithmeticFusedSymbolicRecursivePair.pair_ren in v. pose proof (m _ ct) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 eapply (ArithmeticFusedSymbolicFixedCell.descend J (rename_parameters f Q)(ren f right) false (rn f n)(rn f k)(rn f U)(rn f T)(rn f A)(rn f B)(rn f y)(rn f j)(rn f z)(rn f r)(rn f C) _ mm (and_right _ _ _ v) eq).
 intros K g q rd H1 move v1. pose proof (move _ a) as a1;rewrite ArithmeticFusedSymbolicRecursivePair.children_ren,ArithmeticCapturedBetaEndpoint.model_comp in a1;repeat rewrite ArithmeticEquality.rename_term_comp in a1.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in v1;repeat rewrite ArithmeticEquality.rename_term_comp in v1.
 pose proof (move _ mm) as m1;rewrite conditions_rename,ArithmeticCapturedBetaEndpoint.model_comp in m1.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. eapply (use K (fun i=>g(f i))(ren g p) q (rn g H) H1
 (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move));eapply ArithmeticFusedSymbolicRecursivePair.combine;[exact m1|rewrite <-children_comp;exact a1|rewrite <-children_comp;exact v1].
Qed.
Definition descent G Q left right stamp n D k U t T ann b x h u y j z r L C X (mq:derives G (conditions Q))
 (fit:derives G (Le (Succ stamp)(ArithmeticTypingRowDescent.carrier Q)))
 (typing:derives G (ArithmeticFusedSymbolicRecursiveTyping.source Q (Succ stamp)(Succ n)D t T))
 (tr:derives G (pair Q left right n k U t T x h u y j z r L C))(literal:derives G (Eq t (lam ann b)))
 (use:forall J f A B db p q H K,mv G J f->
 derives J (ArithmeticFusedSymbolicRecursiveTyping.children (rename_parameters f Q)(rn f stamp)(Succ(rn f n))(rn f D)(rn f ann)(rn f b)(rn f T) A B db)->
 derives J (fork (rename_parameters f Q)(ren f left)(ren f right) (rn f n)(rn f k)(rn f U)(rn f b)B (rn f x)(rn f h)(rn f u)(rn f y)(rn f j)(rn f z)(rn f r)p q H K)->
 derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticFusedSymbolicRecursiveTyping.descend;[exact mq|exact fit|exact typing|exact literal|]. intros J f A B db m ty.
 pose proof (m _ mq) as mm;rewrite conditions_rename in mm. pose proof (m _ tr) as trace;rewrite ArithmeticFusedSymbolicRecursivePair.pair_ren in trace.
 pose proof (m _ literal) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 assert (st:derives J (Eq (rn f t)(lam A (rn f b)))) by (eapply transitivity;[exact lit|apply ArithmeticBinaryConstructors.binary_equal;[exact (and_left _ _ _ ty)|apply eq_reflexivity]]).
 eapply project;[exact mm|exact trace|exact st|exact (and_left _ _ _ (and_right _ _ _ ty))|].
 intros K g p q H K0 move got. rewrite ArithmeticCapturedBetaEndpoint.model_comp in got;repeat rewrite ArithmeticEquality.rename_term_comp in got;rewrite fork_comp in got.
 pose proof (move _ ty) as ty1;unfold ArithmeticFusedSymbolicRecursiveTyping.children in ty1;cbn [rename_formula rename_term] in ty1;
 rewrite !ArithmeticFusedSymbolicRecursiveTyping.source_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in ty1;
 cbn [rename_term] in ty1;rewrite ArithmeticCapturedBetaEndpoint.model_comp in ty1;repeat rewrite ArithmeticEquality.rename_term_comp in ty1.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;exact (use K (fun i=>g(f i))(rn g A)(rn g B)(rn g db)p q H K0
 (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) ty1 got).
Qed.
End ArithmeticFusedSymbolicFixedDescent.
Print Assumptions ArithmeticFusedSymbolicFixedDescent.descent.
