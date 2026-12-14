(** A subject and its classified product descend together at any cutoff.
    Shift functionality identifies the two actual lifted operands. Both
    retained readbacks and both finite sweeps then form another pair. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFactTransport
 ArithmeticShiftFunctionality ArithmeticTypingRowDescent ArithmeticFusedSymbolicRecursiveBinder ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypedSourcePackets ArithmeticNormalHistorySyntax
 ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax.
Module ArithmeticFusedSymbolicRecursivePair.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell. Local Abbreviation children:=ArithmeticFusedSymbolicRecursiveBinder.children.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition pair Q l r n k U t T x h u y j z rounds L C:=And (cell Q l n k U t x h u rounds L) (cell Q r n k U T y j z rounds C).
Lemma pair_ren Q l r n k U t T x h u y j z rounds L C f:rename_formula f (pair Q l r n k U t T x h u y j z rounds L C)=
 pair (rename_parameters f Q)(ren f l)(ren f r)(rn f n)(rn f k)(rn f U)(rn f t)(rn f T)(rn f x)(rn f h)(rn f u)
 (rn f y)(rn f j)(rn f z)(rn f rounds)(rn f L)(rn f C).
Proof. unfold pair;cbn [rename_formula];rewrite !ArithmeticFusedSymbolicRecursiveBinder.cell_ren;reflexivity. Qed.
Lemma children_ren Q obs lam0 n k U a t x h u r p L C f:rename_formula f (children Q obs lam0 n k U a t x h u r p L C)=
 children (rename_parameters f Q)(ren f obs)lam0(rn f n)(rn f k)(rn f U)(rn f a)(rn f t)(rn f x)(rn f h)(rn f u)(rn f r)(ren f p)(rn f L)(rn f C).
Proof. unfold children,ArithmeticCapturedBinderRead.binder;cbn [rename_formula rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,
 fact_rename,!ArithmeticFusedSymbolicRecursiveBinder.cell_ren;reflexivity. Qed.
Definition operand G Q pass n k U V t x h u r L (eq:derives G (Eq U V))(a:derives G (cell Q pass n k U t x h u r L)):
 derives G (cell Q pass n k V t x h u r L).
Proof.
 pose (old:=and_left _ _ _ (and_right _ _ _ a)).
 apply and_intro;[exact (and_left _ _ _ a)|apply and_intro;[apply and_intro;[|exact (and_right _ _ _ old)]|exact (and_right _ _ _ (and_right _ _ _ a))]].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ old)];eqs.
Defined.
Definition fork Q l r n k U b B x h u y j z rounds (p q:nat->term) L C:=
 And (Eq x (lam (p 1)(p 2)))(And (Eq y (pi (q 1)(q 2)))(And (Eq u (lam (p 5)(p 6)))(And (Eq z (pi (q 5)(q 6)))
 (And (fact (syntax_table Q)(Succ(syntax_bound Q)) Shift [Zero;U;p 0])(And (Eq (q 0)(p 0))
 (And (Eq (p 1)(q 1))(And (Eq (p 5)(q 5))(And (Le (Succ(p 4)) h)(And (Le (Succ(q 4)) j)
 (pair Q l r (Succ n)(Succ k)(p 0) b B (p 2)(p 4)(p 6)(q 2)(q 4)(q 6) rounds L C)))))))))).
Definition combine G Q l r n k U A b B x h u y j z rounds p q ld L rd C
 (m:derives G (conditions Q))(a:derives G (children Q l true n k U A b x h u rounds p ld L))
 (v:derives G (children Q r false n k U A B y j z rounds q rd C)):
 derives G (fork Q l r n k U b B x h u y j z rounds p q L C).
Proof.
 pose (e:=ArithmeticShiftFunctionality.shift_unique _ _ _ Zero U (q 0)(p 0)(original_model _ _ m) ltac:(field v) ltac:(field a)).
 assert (rc:derives G (cell Q r (Succ n)(Succ k)(p 0) B (q 2)(q 4)(q 6) rounds C)) by (eapply operand;[exact e|field v]).
 assert (ld0:derives G (cell Q l n k U A (p 1)(p 3)(p 5) rounds ld)) by field a.
 assert (rd0:derives G (cell Q r n k U A (q 1)(q 3)(q 5) rounds rd)) by field v.
 pose (dom:=ArithmeticCapturedPairedBinders.same G Q n k U A _ _ _ _ _ _ m (and_left _ _ _ (and_right _ _ _ ld0))(and_left _ _ _ (and_right _ _ _ rd0))).
 unfold fork,pair;repeat first [field a|field v|field dom|exact e|exact rc|apply and_intro].
Defined.
Definition project G Q left right n k U t T A b B x h u y j z r L C X (mq:derives G (conditions Q))
 (tr:derives G (pair Q left right n k U t T x h u y j z r L C))(st:derives G (Eq t (lam A b)))(ct:derives G (Eq T (pi A B)))
 (use:forall J f lp rp p q H K,mv G J f->derives J (fork (rename_parameters f Q) lp rp (rn f n)(rn f k)(rn f U)(rn f b)(rn f B)
 (rn f x)(rn f h)(rn f u)(rn f y)(rn f j)(rn f z)(rn f r)p q H K)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticFusedSymbolicRecursiveBinder.descend G Q left true n k U t A b x h u r L X mq (and_left _ _ _ tr) st).
 intros J f lp p ld H m a. pose proof (m _ mq) as mm;rewrite conditions_rename in mm.
 pose proof (m _ tr) as v;rewrite pair_ren in v. pose proof (m _ ct) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 eapply (ArithmeticFusedSymbolicRecursiveBinder.descend J (rename_parameters f Q)(ren f right) false (rn f n)(rn f k)(rn f U)(rn f T)(rn f A)(rn f B)(rn f y)(rn f j)(rn f z)(rn f r)(rn f C) _ mm (and_right _ _ _ v) eq).
 intros K g rp q rd H1 move v1. pose proof (move _ a) as a1;rewrite children_ren,ArithmeticCapturedBetaEndpoint.model_comp in a1;repeat rewrite ArithmeticEquality.rename_term_comp in a1.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in v1;repeat rewrite ArithmeticEquality.rename_term_comp in v1.
 pose proof (move _ mm) as m1;rewrite conditions_rename,ArithmeticCapturedBetaEndpoint.model_comp in m1.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. eapply (use K (fun i=>g(f i))(ren g lp)rp(ren g p) q (rn g H) H1
 (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move));eapply combine;[exact m1|exact a1|exact v1].
Qed.
Definition descent G Q left right stamp n D k U t T ann b x h u y j z r L C X (mq:derives G (conditions Q))
 (fit:derives G (Le (Succ stamp)(ArithmeticTypingRowDescent.carrier Q)))
 (typing:derives G (ArithmeticFusedSymbolicRecursiveTyping.source Q (Succ stamp)(Succ n)D t T))
 (tr:derives G (pair Q left right n k U t T x h u y j z r L C))(literal:derives G (Eq t (lam ann b)))
 (use:forall J f A B db lp rp p q H K,mv G J f->
 derives J (ArithmeticFusedSymbolicRecursiveTyping.children (rename_parameters f Q)(rn f stamp)(Succ(rn f n))(rn f D)(rn f ann)(rn f b)(rn f T) A B db)->
 derives J (fork (rename_parameters f Q) lp rp (rn f n)(rn f k)(rn f U)(rn f b)B (rn f x)(rn f h)(rn f u)(rn f y)(rn f j)(rn f z)(rn f r)p q H K)->
 derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticFusedSymbolicRecursiveTyping.descend;[exact mq|exact fit|exact typing|exact literal|]. intros J f A B db m ty.
 pose proof (m _ mq) as mm;rewrite conditions_rename in mm. pose proof (m _ tr) as trace;rewrite pair_ren in trace.
 pose proof (m _ literal) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 assert (st:derives J (Eq (rn f t)(lam A (rn f b)))) by (eapply transitivity;[exact lit|apply ArithmeticBinaryConstructors.binary_equal;[exact (and_left _ _ _ ty)|apply eq_reflexivity]]).
 eapply project;[exact mm|exact trace|exact st|exact (and_left _ _ _ (and_right _ _ _ ty))|].
 intros K g lp rp p q H K0 move got. rewrite ArithmeticCapturedBetaEndpoint.model_comp in got;repeat rewrite ArithmeticEquality.rename_term_comp in got.
 pose proof (move _ ty) as ty1;unfold ArithmeticFusedSymbolicRecursiveTyping.children in ty1;cbn [rename_formula rename_term] in ty1;
 rewrite !ArithmeticFusedSymbolicRecursiveTyping.source_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in ty1;
 cbn [rename_term] in ty1;rewrite ArithmeticCapturedBetaEndpoint.model_comp in ty1;repeat rewrite ArithmeticEquality.rename_term_comp in ty1.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;exact (use K (fun i=>g(f i))(rn g A)(rn g B)(rn g db)lp rp p q H K0
 (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) ty1 got).
Qed.
End ArithmeticFusedSymbolicRecursivePair.
Print Assumptions ArithmeticFusedSymbolicRecursivePair.project.
Print Assumptions ArithmeticFusedSymbolicRecursivePair.descent.
