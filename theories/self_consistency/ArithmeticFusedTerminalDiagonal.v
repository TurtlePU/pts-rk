(** A captured function of type (Pi x : U0. x) applied to a captured
    argument u : U0 has terminal type u. The classifier can contain free
    variables, and the query can insert at any permitted cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticQuoteOutputSyntax ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalOperations ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters
 ArithmeticWorkerConstructionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureModalWorld ArithmeticFusedFutureModalProducts
 ArithmeticFusedCapturedSlots ArithmeticFusedTerminalProductSorts ArithmeticFusedTerminalTopVariable
 ArithmeticFusedTerminalNormalArgument ArithmeticFusedTerminalApplication.
Module ArithmeticFusedTerminalDiagonal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module T:=ArithmeticFusedFutureModalProducts.ArithmeticFusedFutureModalProducts.
Local Abbreviation retained:=ArithmeticFusedFutureModalWorld.Retained.
Local Abbreviation s0:=(unary TSort (nc 0)). Local Abbreviation v0:=(unary TVar (nc 0)).
Local Abbreviation prod0:=(binary TPi s0 v0). Local Abbreviation app:=(binary TApp).
Local Abbreviation w0:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation cert:=ArithmeticQuoteOutputSyntax.certificate.
Local Abbreviation q0:=ArithmeticFusedTerminalProductSorts.read0.
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition inputs P n D f u:=let q:=W.core P in And (ArithmeticTypingOffsetSetup.conditions q)
 (And (W.all P n D f prod0) (And (W.all P n D u s0)
 (And (T.domain (retained P) n D s0 (nc 0) Zero q0) (And (T.codomain (retained P) n D s0 v0 (nc 0) Zero)
 (And (ArithmeticNormalizedFacts.fact (Q.src_aux q) (Succ (Q.src_bound q)) ArithmeticNormalizedProgram.Normal [n;u])
 (And (fact (Q.scope_table q) (Succ (Q.scope_bound q)) Scope [n;prod0])
 (And (fact (Q.scope_table q) (Succ (Q.scope_bound q)) Scope [Succ n;v0])
 (fact (Q.src_original q) (Succ (Q.src_bound q)) Substitute [Zero;u;v0;u])))))))).
Lemma inputs_ren P n D f u h:rename_formula h (inputs P n D f u)=inputs (W.ren h P) (rename_term h n) (rename_term h D) (rename_term h f) (rename_term h u).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,!W.all_ren,T.domain_ren,T.codomain_ren,ArithmeticNormalizedFacts.fact_rename,!ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition observe G P n D f u (p:derives G (inputs P n D f u))
 (qr:derives G (cert true (Q.src_bound (W.core P)) (Q.src_aux (W.core P)) n u)):
 derives G (W.all P n D (app f u) u).
Proof.
 pose proof (renaming _ _ S p) as pp;rewrite inputs_ren in pp.
 eapply ex_elim;[exact qr|].
 unfold shift_formula;rewrite W.all_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply (ArithmeticFusedTerminalApplication.from_operands _ (W.ren S P) (shift_term n) (shift_term D) (shift_term f)
 (shift_term u) s0 v0 (shift_term u) (nc 0) Zero (nc 0) Zero q0 (Var 0) (shift_term u) (Var 0));
 try solve [apply under;field pp|do 2 eapply and_right;apply here].
 unfold ArithmeticFusedTerminalApplication.fields.
 do 4 (apply and_intro;[apply under;field pp|]).
 apply and_intro;[do 2 eapply and_right;apply here|apply and_intro;apply under;field pp].
Defined.
Section Physical.
Context (G:list formula) (s:setup) (v:frame) (w Z:term) (r:R.ready G s v w Z)
 (active:derives G (Le (Succ Zero) (duration s))).
Let n:=depth v. Let D:=context v. Let q:=target s. Let p:=w0 s v.
Let m:=ArithmeticFusedFutureWindow.prefix G s v (R.facts r R.Started).
Definition compact_model:derives G (conditions (K s)).
Proof. eapply ArithmeticWorkerConstructionSetup.source_conditions;exact (and_left _ _ _ (and_right _ _ _ (R.facts r R.Funding))). Defined.
Definition application f u (ft:derives G (W.all p n D f prod0)) (ut:derives G (W.all p n D u s0))
 (nf:derives G (ArithmeticHereditaryNormalSyntax.normal (K s) n u)):derives G (W.all p n D (app f u) u).
Proof.
 pose proof (ArithmeticFusedTerminalProductSorts.domain G s v w Z r active) as dom.
 pose proof (ArithmeticFusedTerminalProductSorts.zero_grade G s v w Z r active) as grade.
 eapply observe;[|exact (ArithmeticFusedTerminalNormalArgument.quoted _ s n u compact_model m nf)].
 unfold inputs;apply and_intro;[exact m|apply and_intro;[exact ft|apply and_intro;[exact ut|apply and_intro;[exact dom|]]]].
 apply and_intro;[apply and_intro;[exact grade|apply and_intro;[field dom|exact (ArithmeticFusedTerminalTopVariable.latest _ s v w Z r active)]]|].
 apply and_intro;[exact (ArithmeticFusedTerminalNormalArgument.normal G s n u compact_model m nf)|].
 apply and_intro;[eapply ArithmeticTypingOffsetModels.old_scope_fact;[exact m|exact (ArithmeticFusedTerminalTopVariable.product_scope _ s v w Z r active)]|].
 apply and_intro;[eapply ArithmeticTypingOffsetModels.old_scope_fact;[exact m|exact (ArithmeticFusedTerminalTopVariable.variable_scope _ s v w Z r active)]|].
 exact (ArithmeticFusedTerminalNormalArgument.substitution G s n u compact_model m nf grade).
Defined.
Definition stored J seed grade E i j f u
 (slots:derives G (ArithmeticFusedCapturedSlots.slots (K s) J p seed grade n D E))
 (env_nf:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) n E))
 (gf:derives G (get (K s) E i f)) (gu:derives G (get (K s) E j u))
 (tf:derives G (typing J n D f prod0)) (tu:derives G (typing J n D u s0)):
 derives G (W.all p n D (app f u) u).
Proof. eapply application;[exact (ArithmeticFusedTerminalApplication.slot _ _ _ _ _ _ _ _ _ i _ _ slots gf tf)|
 exact (ArithmeticFusedTerminalApplication.slot _ _ _ _ _ _ _ _ _ j _ _ slots gu tu)|
 exact (ArithmeticHereditaryNormalOperations.lookup_normal _ _ _ _ _ _ compact_model env_nf gu)]. Defined.
End Physical.
End ArithmeticFusedTerminalDiagonal.
Print Assumptions ArithmeticFusedTerminalDiagonal.stored.
