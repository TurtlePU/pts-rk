(** The source application's raw context and the parent's image prefix fund
    every in-range declaration of the normalized parent context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticSourceTreeInduction ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticSourceStageSelection ArithmeticSourcePremiseInduction ArithmeticSourcePacketAccess
 ArithmeticTypedSourceImageContext ArithmeticTypedSourceImagePrefix ArithmeticTypedSourceVariableRank ArithmeticTypedSourceContextOrigin ArithmeticFundedDeclarationLookup
 ArithmeticSourceApplicationContext ArithmeticTypedSourceApplicationWindow ArithmeticAdditionCancellation.
Module ArithmeticSourceApplicationDeclarationOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation prefix:=ArithmeticTypedSourceImagePrefix.prefix.
Local Abbreviation cap c:= (ArithmeticTermTowerBounds.iterate 177 c).
Record origin G (e:fs) mid n C D:=Origin {
 size:term;
 context_row:derives G (fact (e 1)(Succ(e 0)) Context [n;C]);
 bounds:derives G (And (Le n size)(Le C size));
 room:derives G (Le (cap size)(e 0));
 image:derives G (prefix (e 0)(e 1)(at_model mid) n C D)}.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition lift G e mid n C D J f (m:mv G J f) (O:origin G e mid n C D):origin J (act f e)(moved f mid)(rn f n)(rn f C)(rn f D).
Proof. destruct O as [c raw0 b paid px];eapply (Origin _ _ _ _ _ _ (rn f c));[carry m raw0 fact_rename|exact (m _ b)| |].
 - pose proof (m _ paid) as h;cbn [rename_formula] in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof (m _ px) as h;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename,at_model_rename in h;exact h.
Defined.
Definition first G b e c z C n f g s (M:ArithmeticSourceTreeInduction.certificate G e)
 (T:derives G (ArithmeticSourcePremiseInduction.source e c (ArithmeticSourcePacketAccess.claim b z C f g s))) (N:derives G (fact (e 1)(Succ(e 0)) Natural [z;n])):
 derives G (And (Le n c)(Le C c)).
Proof. destruct b;[eapply (ArithmeticTypedSourceVariableRank.coordinates G (e 0)(e 1) c ArithmeticTypedSourceContextOrigin.equal_case z C _ n)|
 eapply (ArithmeticTypedSourceVariableRank.coordinates G (e 0)(e 1) c ArithmeticTypedSourceContextOrigin.type_case z C _ n)];first [exact M|exact T|exact N]. Defined.
Definition build G b e a mid i d c z C n D f g s (M:ArithmeticSourceTreeInduction.certificate G e) (SG:derives G (supplied e))
 (FI:derives G (begins e a)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (EI:derives G (Eq (index a) i))
 (EM:derives G (Eq (index mid)(ArithmeticTypedSourceApplicationWindow.child_end i d)))
 (T:derives G (ArithmeticSourcePremiseInduction.source e c (ArithmeticSourcePacketAccess.claim b z C f g s)))
 (P:derives G (And (fact (e 1)(Succ(e 0)) Natural [z;n]) (prefix (e 0)(e 1)(at_model a) n C D)))
 (X:derives G (ArithmeticSourceApplicationContext.guard true e c z C)):origin G e mid n C D.
Proof.
 eapply (Origin G e mid n C D c);[exact (ArithmeticSourceApplicationContext.sample _ _ _ _ _ _ M X (and_left _ _ _ P))|
 exact (first G b e c z C n f g s M T (and_left _ _ _ P))|eapply and_left;exact X|].
 eapply ArithmeticTypedSourceImageContext.prefix_up;[|eapply and_right;exact P].
 eapply ArithmeticSourceStageSelection.between;[exact SG|exact FI|eapply and_left;exact F|].
 eapply right_equality;[apply symmetry;exact EM|eapply left_equality;[apply symmetry;exact EI|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition select G e mid n C D i (M:ArithmeticSourceTreeInduction.certificate G e) (O:origin G e mid n C D) (L:derives G (Le (Succ i) n)):
 derives G (ArithmeticFundedDeclarationLookup.furnished (at_model mid) (size _ _ _ _ _ _ O) n D i).
Proof. destruct O as [c raw0 b paid px];exact (ArithmeticFundedDeclarationLookup.select G (at_model mid) c (e 0)(e 1) n C D i M raw0 (and_left _ _ _ b)(and_right _ _ _ b) paid L px). Defined.
End ArithmeticSourceApplicationDeclarationOrigin.
Print Assumptions ArithmeticSourceApplicationDeclarationOrigin.build.
