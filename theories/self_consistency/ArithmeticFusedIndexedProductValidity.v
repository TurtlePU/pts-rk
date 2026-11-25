(** Interpret the product's formation at every reached vertex. Open the
    domain and codomain observations at that same vertex and quote the domain
    for the ordinary final insertion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFormulaActions
 ArithmeticBoundedClauseSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedModelExistence ArithmeticQuoteOutputSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticScopePolynomialRecovery ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedGradedPaths
 ArithmeticFusedPathAnnotation ArithmeticFusedResidualObservation ArithmeticFusedJointPathLambda ArithmeticFusedJointPathAbstraction ArithmeticFusedJointPathTerminal
 ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedProductPath ArithmeticFusedFramedTerminalProduct.
Module ArithmeticFusedIndexedProductValidity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module T:=ArithmeticFusedJointPathLambda.ArithmeticFusedJointPathLambda.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Local Abbreviation core p:=(W.core (T.world p)). Local Abbreviation pr p:=(W.price (T.world p)).
Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node. Local Abbreviation rn:=rename_term.
Local Abbreviation grd p c l:=(fact (Q.src_original (core p)) (Succ (Q.src_bound (core p))) Natural [c;l]).
Local Abbreviation qsmall:=ArithmeticFusedDomainQuotation.small.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition fee price:=Add (ArithmeticPolynomialWorkerScope.capacity price) (ArithmeticFusedDomainQuotation.capacity price).
Lemma fee_ren price f:rn f (fee price)=fee (rn f price).
Proof. unfold fee;cbn [rename_term];rewrite ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename;reflexivity. Qed.
Definition quote G q limit n b (m:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (money:derives G (Le (fee limit) (Q.src_bound q))) (bn:derives G (Le n limit)) (bb:derives G (Le b limit))
 (nf:derives G (ArithmeticFusedPathAnnotation.normal q n b)):
 derives G (ArithmeticQuoteOutputSyntax.certificate true (Q.src_bound q) (Q.src_aux q) n b).
Proof.
 pose proof (renaming _ _ S m) as mv;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mv.
 pose proof (renaming _ _ S money) as mm;cbn [rename_formula] in mm;rewrite fee_ren in mm.
 pose proof (renaming _ _ S nf) as fn;unfold ArithmeticFusedPathAnnotation.normal in fn;rewrite fact_rename in fn.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G (qsmall limit) (Q.src_original q) (Succ (Q.src_bound q)) (Succ (qsmall limit)))|].
 unfold shift_formula;rewrite ArithmeticQuoteOutputSyntax.certificate_rename.
 eapply (ArithmeticFusedJointPathTerminal.quote_model _ (Q.rename_parameters S q) (shift_term limit) (Var 0) (shift_term n) (shift_term b));
 [apply under;exact mv|apply under;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact mm]|
 apply under;eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact mm]| |apply under;exact (renaming _ _ S bn)|
 apply under;exact (renaming _ _ S bb)|apply under;exact fn].
 unfold shift_term;rewrite <-ArithmeticFusedDomainQuotation.small_rename;eapply and_right;apply here.
Defined.
Definition ingredients p size i b j c l:=And (ArithmeticFusedIndexedProductPath.inputs p size i b j)
 (And (grd p c l) (And (fact (Q.src_original (core p)) (Succ (Q.src_bound (core p))) Maximum [Succ i;j;l])
 (And (W.room (T.world p)) (And (Le (fee (pr p)) (Q.src_bound (core p)))
   (O.validity (T.world p) (T.seed p) (Succ (T.grade p)) (T.child p)))))).
Lemma ingredients_ren p size i b j c l f:rename_formula f (ingredients p size i b j c l)=
 ingredients (T.ren f p) (rn f size) (rn f i) (rn f b) (rn f j) (rn f c) (rn f l).
Proof. unfold ingredients;cbn [rename_formula];rewrite ArithmeticFusedIndexedProductPath.inputs_ren,!fact_rename,W.room_ren,fee_ren,O.validity_ren;reflexivity. Qed.
Definition transport G p a n D A B c x U (et:derives G (Eq x (pi A B))) (eu:derives G (Eq U (sort c)))
 (val:derives G (O.terminal p a n D (pi A B) (sort c))):derives G (O.terminal p a n D x U).
Proof.
 pose proof (eq_subst G (pi A B) x (O.terminal (W.ren S p) (shift_term a) (shift_term n) (shift_term D)
   (Var 0) (shift_term (sort c))) (symmetry _ _ _ et)) as tx.
 pose proof (eq_subst G (sort c) U (O.terminal (W.ren S p) (shift_term a) (shift_term n) (shift_term D)
   (shift_term x) (Var 0)) (symmetry _ _ _ eu)) as tu.
 unfold inst in tx,tu;rewrite !O.terminal_sub,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!instantiate_shift_term in tx,tu.
 exact (tu (tx val)). Defined.
Definition room_same G P0 (r:derives G (W.room P0)):
 derives G (W.room (ArithmeticFusedFramedTerminalProduct.at_price P0 (W.price P0))).
Proof. destruct P0;exact r. Defined.
Definition finish G p size i b j c l a n D x U A B (data:derives G (ingredients p size i b j c l))
 (small:derives G (Le n (T.width0 p))) (vertex:derives G (ArithmeticFusedIndexedProductEdge.point p a n D b c x U A B)):
 derives G (O.terminal (T.world p) a n D x U).
Proof.
 pose proof (and_left _ _ _ data) as inp. pose proof (and_right _ _ _ inp) as setup.
 pose proof (and_left _ _ _ setup) as dom. pose proof (and_left _ _ _ (and_right _ _ _ setup)) as pay.
 pose proof (and_right _ _ _ (and_right _ _ _ vertex)) as v. pose proof (and_left _ _ _ v) as ast.
 pose proof (and_right _ _ _ (and_right _ _ _ v)) as states. pose proof (and_left _ _ _ states) as src.
 pose proof (and_right _ _ _ states) as child. pose proof (and_left _ _ _ child) as dst.
 assert (bn:derives G (Le n (pr p))) by (eapply transitive;[exact small|field pay]).
 assert (ba:derives G (Le A (pr p))) by (eapply transitive;[field ast|field pay]).
 pose proof (O.observe G (T.world p) (T.seed p) (T.grade p) (T.ann p) a n D A (sort (T.rank p)) ltac:(field dom) ltac:(field v)) as dv.
 pose proof (O.observe G (T.world p) (T.seed p) (Succ (T.grade p)) (T.child p) a (Succ n) (ext D A) B (sort b) ltac:(field data) ltac:(field child)) as cv.
 eapply transport;[field vertex|field vertex|].
 eapply (ArithmeticFusedFramedTerminalProduct.from_quote _ (T.world p) (pr p) a n D A B (T.rank p) i b j c l);
 [field inp| |field data| |eapply quote;[field inp|field data|exact bn|exact ba|field ast]].
 - apply room_same;field data.
 - unfold ArithmeticFusedFramedTerminalProduct.facts;repeat first [exact bn|exact ba|exact dv|exact cv|
    solve [field (and_right _ _ _ src)]|solve [field (and_right _ _ _ dst)]|solve [field ast]|solve [field dom]|solve [field inp]|solve [field data]|apply and_intro].
Defined.
Definition endpoint G p base size i b j c l D A B a n Y x U (data:derives G (ingredients p size i b j c l))
 (room:derives G (Le (Add base (W.reach (T.world p))) (T.width0 p)))
 (start:derives G (ArithmeticFusedIndexedProductPath.motive p base b c Zero base D (pi A B) (sort c)))
 (path:derives G (P.path (T.world p) (T.seed p) (T.grade p) (node Zero base D (pi A B) (sort c)) (node a n Y x U))):
 derives G (O.terminal (T.world p) a n Y x U).
Proof.
 pose proof (ArithmeticFusedIndexedProductPath.on_path G p base size i b j c Zero base D (pi A B) (sort c) a n Y x U ltac:(field data) room start path) as reached.
 pose proof (ArithmeticFusedJointPathAbstraction.spent G (T.world p) (T.seed p) (T.grade p) Zero base D
   (pi A B) (sort c) a n Y x U (zero _ _) path) as used.
 assert (bn:derives G (Le n (T.width0 p))) by (eapply left_equality;[apply symmetry;field reached|eapply transitive;
 [apply ArithmeticAdditionOrder.right_monotone;exact used|exact room]]).
 pose (cap:=Q.offset_bound (core p)). pose (f:=fun i=>2+i). eapply (eliminate 2 cap);[|field reached].
 unfold raise;rewrite O.terminal_ren. match goal with |- derives ?J _=>assert (mv:forall F,derives G F->derives J (rename_formula f F))
 by (intros F h;apply under;exact (push 2 cap G F h)) end.
 pose proof (mv _ data) as pass;rewrite ingredients_ren in pass.
 eapply (finish _ (T.ren f p) (rn f size) (rn f i) (rn f b) (rn f j) (rn f c) (rn f l) (rn f a) (rn f n) (rn f Y) (rn f x) (rn f U) (Var 1) (Var 0));
 [exact pass|exact (mv _ bn)|apply here].
Defined.
Definition valid G p base size i b j c l D A B (data:derives G (ingredients p size i b j c l))
 (room:derives G (Le (Add base (W.reach (T.world p))) (T.width0 p)))
 (start:derives G (ArithmeticFusedIndexedProductPath.motive p base b c Zero base D (pi A B) (sort c))):
 derives G (O.validity (T.world p) (T.seed p) (T.grade p) (node Zero base D (pi A B) (sort c))).
Proof.
 pose (f:=fun i=>5+i). pose (cap:=ArithmeticFusedInsertionPaths.limit (T.world p)).
 apply introduce,imp_intro. match goal with |- derives (?h::?J) _=>assert (mv:forall F,derives G F->derives (h::J) (rename_formula f F))
 by (intros F y;apply under;exact (push 5 cap G F y));pose proof (here J h) as trail end.
 unfold up in trail;rewrite ArithmeticFusedScopedPaths.node_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in trail.
 pose proof (mv _ data) as pass;rewrite ingredients_ren in pass.
 pose proof (mv _ start) as first;rewrite ArithmeticFusedIndexedProductPath.motive_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in first.
 exact (endpoint _ (T.ren f p) (rn f base) (rn f size) (rn f i) (rn f b) (rn f j) (rn f c) (rn f l) (rn f D) (rn f A) (rn f B)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) pass (mv _ room) first trail).
Defined.
End ArithmeticFusedIndexedProductValidity.
Print Assumptions ArithmeticFusedIndexedProductValidity.valid.
