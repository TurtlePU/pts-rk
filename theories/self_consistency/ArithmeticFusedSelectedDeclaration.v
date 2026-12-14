(** Read an original environment declaration at the actual classifier
    copy. Its occurrence in the callee is synthesized from typing; its
    occurrence in the post-pass operand comes from the right child step. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampWitness ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticSelectedDeclarations
 ArithmeticSelectedDeclarationTransport ArithmeticTypedSourceProductTyping ArithmeticFusedSymbolicClassifierRank
 ArithmeticFusedSymbolicClassifierStamp ArithmeticFusedSelectedClassifier ArithmeticFusedSelectedLexical ArithmeticFusedSelectedOrigins
 ArithmeticGuardedContractumAmbient ArithmeticUniformSweepBetaSource ArithmeticUniformSweepStep ArithmeticUniformStampObservers
 ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticRankedRedexProgram ArithmeticUniformSweepSite
 ArithmeticFusedSelectedOriginRules ArithmeticTypedGuardedContractum ArithmeticUniformSweepChildren ArithmeticScopeViews
 ArithmeticSelectedStampStorage ArithmeticStampGuardCompaction ArithmeticOriginalApplicationOccurrences
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedDeclaration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected. Local Abbreviation mark:=ArithmeticFusedSymbolicClassifierStamp.marked.
Local Abbreviation formed:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation decl:=ArithmeticSelectedDeclarations.tracks. Local Abbreviation var:=(unary TVar).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].

Theorem eligible G X D A B c a i b j l h p s r old d P new W R C T k g
 (M:derives G (ArithmeticSelectedStampLeaves.ready X))(F:ArithmeticUniformSweepBetaSource.frame G p old s d r P)
 (formation:derives G (formed (obs X)(s 1) D A B c a i b j))(classifier:derives G (mark X (s 1) D A B i l h))
 (I:derives G (Le k (s 1)))(V:derives G (Le g (ArithmeticRankStampWitness.width (obs X))))
 (bound:derives G (Le g (rank p)))(source:derives G (decl (prefixes X) (s 1) D k g))
 (argument:derives G (sel (p 9)(guard p)(s 1) k (s 3)(s 5)g)):
 derives G (ArithmeticGuardedContractumAmbient.premise
   (ArithmeticFusedSymbolicClassifierRank.slots X p s r d B l h new W R C T)
   (ArithmeticFusedSelectedClassifier.owners X p) k g).
Proof.
 pose (Y:=obs X).
 pose (typing:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ formation)))))).
 assert (next:derives G (decl (prefixes X)(Succ(s 1))(binary GExtend D A)(Succ k)g)).
 { eapply (ArithmeticSelectedDeclarationTransport.extend G (prefixes X) Y (s 1) D k g A a i B (unary TSort b));
   [field M|exact source|field formation|apply and_intro;field formation|exact typing]. }
 assert (index:derives G (Le (Succ k)(ArithmeticRankStampWitness.width Y))).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact I|].
   apply ArithmeticRankStampNodes.width_le;exact (ArithmeticRankStampNodes.visible G Y _ _ _ _ 0 typing). }
 pose (R0:=ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F).
 pose (post:=and_left _ _ _ R0).
 assert (depth:derives G (Le (s 1)(rank p))).
 { exact (ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p) d (s 1)(r 6)(r 7)(s 7)(r 8) 1 (and_left _ _ _ post)). }
 apply and_intro;[apply zero|apply and_intro;[exact I|apply and_intro;[apply ArithmeticRankStampNodes.capacity;exact V|apply and_intro]]].
 - eapply ArithmeticUniformSweepStep.use;[do 2 eapply and_right;exact R0|eapply transitive;[exact I|exact depth]|exact bound|exact I|exact argument].
 - eapply (choose G X (Succ(s 1))(binary GExtend D A)B l (Succ k)g);
   [do 2 eapply and_right;eapply and_left;exact classifier|exact index|exact V|apply ArithmeticSuccessorDeductions.successor_monotone;exact I|exact next].
Qed.

Definition query G p n t l i g k
 (all:derives G (ArithmeticFusedSelectedOrigins.all p n t l))
 (I:derives G (Le i (rank p)))(V:derives G (Le g (rank p)))(eligible:derives G (ArithmeticFusedSelectedOrigins.inputs p i g))
 (level:derives G (Eq (Add (p 15) k)(Add i n))):derives G (And (Le k n)(sel (p 9)(guard p)n k t l g)).
Proof.
 pose (q:=ArithmeticFusedSelectedOrigins.named p i g).
 eapply (ArithmeticFusedSelectedLexical.open_position G q n t l);[exact (ArithmeticFusedSelectedOrigins.use _ _ _ _ _ _ _ all I V eligible)|].
 intros J f z m below position;cbn [rename_formula];rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren.
 pose (same:=ArithmeticAdditionCancellation.cancel_left J z (rn f k)(rn f(p 15))
   (transitivity _ _ _ _ (and_left _ _ _ position)(symmetry _ _ _ (m _ level)))).
 apply and_intro;[eapply left_equality;[exact same|exact below]|].
 eapply ArithmeticFactTransport.transport;[|eapply and_right;exact position];repeat first [split|exact tt|apply eq_reflexivity|exact same].
Defined.
Theorem variable G p n c l i g k W R
 (M:derives G (ArithmeticUniformStampObservers.models p))(raw0:derives G (raw W R (Succ W)))
 (all:derives G (ArithmeticFusedSelectedOrigins.all p n (var c) l))
 (I:derives G (Le i (rank p)))(V:derives G (Le g (rank p)))(eligible:derives G (ArithmeticFusedSelectedOrigins.inputs p i g))
 (level:derives G (Eq (Add (p 15) k)(Add i n)))(num:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [c;k])):derives G (Eq l g).
Proof.
 eapply (ArithmeticSelectedStampViews.variable_across G (guard p)(p 9)(ArithmeticOffsetShiftEnvelopes.limit(p 1))(p 6) W R n k c l g).
 - exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))))).
 - exact raw0.
 - field M.
 - eapply and_right;exact (query _ _ _ _ _ _ _ _ all I V eligible level).
 - exact num.
Qed.

Theorem original G X Y D A B c a i b j l h p q s r old d P new W R C T k g E f U orig M0
 (M:derives G (ArithmeticSelectedStampLeaves.ready X))(N:derives G (ArithmeticSelectedStampLeaves.ready Y))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r P)
 (S:ArithmeticUniformSweepSite.site G M0 p q d (ArithmeticRankedRedexProgram.Application old) s (r 9))
 (formed0:derives G (formed (obs X)(s 1) D A B c a i b j))(classifier:derives G (mark X (s 1) D A B i l h))
 (I:derives G (Le k (s 1)))(V:derives G (Le g (ArithmeticRankStampWitness.width (obs X))))
 (V0:derives G (Le g (ArithmeticRankStampWitness.width (obs Y))))(room:derives G (Le g(rank p)))
 (callee:derives G (decl (prefixes X)(s 1)D k g))(caller:derives G (decl (prefixes Y)(s 1)E k g))
 (typed0:derives G (ArithmeticOriginalApplicationOccurrences.origin Y (s 1) E f (s 3) U orig))
 (label:derives G (Eq (orig 12)(s 5))):
 derives G (ArithmeticGuardedContractumAmbient.premise
  (ArithmeticFusedSymbolicClassifierRank.slots X p s r d B l h new W R C T)(ArithmeticFusedSelectedClassifier.owners X p) k g).
Proof.
 pose (models:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose (nodes:=ArithmeticUniformSweepChildren.rows G p false old s models (ArithmeticUniformSweepSite.parent S)(ArithmeticUniformSweepSite.checked S)).
 pose (scopes:=ArithmeticScopeViews.node_children G AppNode (p 1)(p 3)(s 1)(s 2)(s 3)(and_left _ _ _ models)(ArithmeticUniformSweepSite.source_scoped S)).
 pose (operand:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ typed0))))).
 pose (origin:=ArithmeticTypedGuardedContractum.guarded G Y (s 1) E (s 3)(orig 3)(orig 12)(orig 13) N operand).
 eapply eligible;[exact M|exact F|exact formed0|exact classifier|exact I|exact V|exact room|exact callee|].
 eapply (ArithmeticUniformStampObservers.select G p (ArithmeticSelectedStampStorage.size(obs Y))(selections Y)(syntax_bound(obs Y))(syntax_table(obs Y))(binders Y)
  (s 0)(s 1)(s 3)(s 5)(s 7)(s 8)k g);[exact models|eapply and_right;exact nodes|eapply ArithmeticStampGuardCompaction.seed;exact origin| |eapply and_right;exact scopes|exact I|exact room].
 eapply ArithmeticFactTransport.transport;[|eapply (choose G Y (s 1) E (s 3)(orig 12)k g)];
 [repeat first [split|exact tt|apply eq_reflexivity|exact label]|do 2 eapply and_right;exact operand| |exact V0|exact I|exact caller].
 eapply transitive;[exact I|apply ArithmeticRankStampNodes.width_le;apply (ArithmeticRankStampNodes.visible G (obs Y)(s 1) E (s 3)(orig 0) 0);field (and_left _ _ _ typed0)].
Qed.

Theorem later G X D A B c a i b j l h p q s r old d P new W R C T index k g
 (M:derives G (ArithmeticSelectedStampLeaves.ready X))(F:ArithmeticUniformSweepBetaSource.frame G p old s d r P)
 (S:ArithmeticUniformSweepSite.site G ArithmeticFusedSelectedOrigins.motive p q d (ArithmeticRankedRedexProgram.Application old) s (r 9))
 (formed0:derives G (formed (obs X)(s 1) D A B c a i b j))(classifier:derives G (mark X (s 1) D A B i l h))
 (V:derives G (Le g (ArithmeticRankStampWitness.width (obs X))))
 (source:derives G (decl (prefixes X) (s 1) D k g))(old_origin:derives G (ArithmeticFusedSelectedOrigins.inputs p index g))
 (level:derives G (Eq (Add (p 15) k)(Add index(s 1)))):
 derives G (ArithmeticGuardedContractumAmbient.premise
  (ArithmeticFusedSymbolicClassifierRank.slots X p s r d B l h new W R C T)(ArithmeticFusedSelectedClassifier.owners X p) k g).
Proof.
 pose (sizes:=ArithmeticFusedSelectedOrigins.bounds G p q index g (ArithmeticUniformSweepSite.enabled S) old_origin).
 pose (both:=ArithmeticFusedSelectedOriginRules.descend G p q d false old s (r 9) S).
 pose (original:=ArithmeticFusedSelectedOrigins.origin_out _ _ _ _ _ _ _ (and_right _ _ _ both)).
 pose (occurrence:=query G p (s 1)(s 3)(s 5)index g k original (and_left _ _ _ sizes)(and_right _ _ _ sizes) old_origin level).
 eapply eligible;[exact M|exact F|exact formed0|exact classifier|eapply and_left;exact occurrence|exact V|eapply and_right;exact sizes|exact source|eapply and_right;exact occurrence].
Qed.
End ArithmeticFusedSelectedDeclaration.
Print Assumptions ArithmeticFusedSelectedDeclaration.original.
Print Assumptions ArithmeticFusedSelectedDeclaration.later.
Print Assumptions ArithmeticFusedSelectedDeclaration.variable.
