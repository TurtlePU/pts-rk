(** Literal stamp-copy is functional across independent raw and copy
    observers, for any source row. Inversion itself supplies the source
    shape and all child rows needed for bounded induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticRankedRedexProgram ArithmeticStampCopyProgram ArithmeticStampCopyViews ArithmeticStampCopyCases ArithmeticStampCopyAgreementRows ArithmeticStampCopyAgreementSyntax ArithmeticStampCopyUnrankedSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticStampCopyUnranked.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyProgram.ArithmeticStampCopyProgram ArithmeticStampCopyAgreementSyntax.ArithmeticStampCopyAgreementSyntax ArithmeticStampCopyAgreementRows.ArithmeticStampCopyAgreementRows ArithmeticStampCopyUnrankedSyntax.ArithmeticStampCopyUnrankedSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Ltac obs H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in obs v].
Definition node (b bit:bool):kind:=if b then Binder bit else AppNode.
Definition combine (b:bool) (s:fs) x y:=if b then ArithmeticRankedRedexProgram.binder_stamp (s 7)(s 8) x y else ArithmeticRankedRedexProgram.app_stamp (s 7) x y.
Definition right_parts G p b bit s k a X (M:derives G (observers p))(O:derives G (cp p true k (source (node b bit) s)(stamp (node b bit) s) a))
 (use:forall K f x y,ext G K f->derives K (Eq (rn f a)(combine b (ren f s) x y))->derives K (cp (ren f p) true (rn f k)(rn f(s 3))(rn f(s 5)) x)->derives K (cp (ren f p) true (child_cut b (rn f k))(rn f(s 4))(rn f(s 6)) y)->derives K (rename_formula f X)):derives G X.
Proof. destruct b.
 - eapply (ArithmeticStampCopyViews.binder G (p 8)(p 9)(p 10)(p 11)(p 12) k (s 3)(s 4)(s 5)(s 6)(s 7)(s 8) bit a);[obs M|destruct bit;exact O|exact use].
 - eapply (ArithmeticStampCopyViews.application G (p 8)(p 9)(p 10)(p 11)(p 12) k (s 3)(s 4)(s 5)(s 6)(s 7) a);[obs M|exact O|exact use].
Defined.
Definition nodes G p b bit s t z (M:derives G (observers p))(I:derives G (prior p t))(E:derives G (Eq (source (node b bit) s) t))
 (B:derives G (cp p true (s 1)(source (node b bit) s)(stamp (node b bit) s) z))
 (L:derives G (cp p false (s 1)(s 3)(s 5)(s 9)))(R:derives G (cp p false (child_cut b (s 1))(s 4)(s 6)(s 10))):derives G (Eq (result (node b bit) s) z).
Proof.
 assert (u:derives G (at_code p (s 3)(s 5))) by (eapply ArithmeticStampCopyUnrankedSyntax.child;[exact I|eapply right_equality;[exact E|destruct b,bit;apply first_bound]|exact L]).
 assert (v:derives G (at_code p (s 4)(s 6))) by (eapply ArithmeticStampCopyUnrankedSyntax.child;[exact I|eapply right_equality;[exact E|destruct b,bit;apply second_bound]|exact R]).
 eapply (right_parts G p b bit s (s 1) z);[exact M|exact B|];intros K f x y m D X Y;cbn [rename_formula];eapply transitivity;[|apply symmetry;exact D].
 pose proof (m _ u) as uu;rewrite at_ren in uu;pose proof (m _ v) as vv;rewrite at_ren in vv;pose proof (m _ L) as ll;rewrite cp_ren in ll;pose proof (m _ R) as rr;rewrite cp_ren in rr.
 pose proof (ArithmeticStampCopyAgreementSyntax.use _ _ _ _ _ _ _ uu ll X) as xx.
 destruct b;cbn [child_cut rename_term] in rr;pose proof (ArithmeticStampCopyAgreementSyntax.use _ _ _ _ _ _ _ vv rr Y) as yy.
 all: apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[exact xx|exact yy]].
Defined.
Definition pair G p t l k a b (M:derives G (observers p))(I:derives G (prior p t))(A:derives G (cp p false k t l a))(B:derives G (cp p true k t l b)):derives G (Eq a b).
Proof.
 eapply (ArithmeticStampCopyCases.invert G (ArithmeticStampCopyViews.parameters (p 4)(p 5)(p 7)(p 6)) (p 12) k t l a);[obs M|exact A|].
 intros K f m q s en ek et el ea V D;pose (Q:=ren f p);pose proof (m _ M) as mm;rewrite observers_ren in mm;pose proof (m _ I) as ii;rewrite prior_ren in ii;pose proof (m _ B) as bb;rewrite cp_ren in bb.
 assert (actual:derives K (cp Q true (s 1)(source q s)(stamp q s)(rn f b))) by (eapply ArithmeticFactTransport.transport;[|exact bb];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]).
 assert (rebase:forall j x y v,derives K (copied (Q 5)(Q 4)(s 0) j x y v)->derives K (cp Q false j x y v)) by (intros j x y v O;eapply ArithmeticFactTransport.transport;[|exact O];repeat first [split|exact tt|apply eq_reflexivity|exact en]).
 cbn [rename_formula];eapply transitivity;[apply symmetry;exact ea|].
 destruct q as [|o|bit|].
 - eapply (ArithmeticStampCopyViews.sort K (Q 8)(Q 9)(Q 10)(Q 11));[obs mm|exact actual].
 - assert (first:derives K (cp Q false (s 1)(source (VarLeaf o) s)(stamp (VarLeaf o) s)(result (VarLeaf o) s))).
   { eapply ArithmeticFactTransport.transport;[|pose proof (m _ A) as aa;rewrite cp_ren in aa;exact aa];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]. }
   exact (ArithmeticStampCopyAgreementRows.variable _ Q (s 1)(s 3)(s 7) _ _ mm first actual).
 - destruct D as [L R];eapply (nodes K Q true bit s (rn f t));[exact mm|exact ii|exact et|exact actual|apply rebase;exact L|apply rebase;exact R].
 - destruct D as [L R];eapply (nodes K Q false false s (rn f t));[exact mm|exact ii|exact et|exact actual|apply rebase;exact L|apply rebase;exact R].
Defined.
Definition each G p t (M:derives G (observers p))(I:derives G (prior p t)):derives G (every p t).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;pose (m:=fun X (V:derives G X)=>push 1 (limit p) G X V).
 apply ArithmeticStampCopyAgreementSyntax.introduce;intros K f k a b v A B.
 eapply pair;[pose proof (v _ (m _ M)) as mm;unfold raise in mm;rewrite !observers_ren in mm;exact mm|pose proof (v _ (m _ I)) as ii;unfold raise in ii;rewrite !prior_ren in ii;exact ii|exact A|exact B].
Defined.
Theorem agree G p t l k a b (M:derives G (observers p))(A:derives G (cp p false k t l a))(B:derives G (cp p true k t l b)):derives G (Eq a b).
Proof.
 assert (all:derives G (All (ArithmeticStampCopyUnrankedSyntax.property p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply every_bounded|];apply all_intro,imp_intro.
   eapply each;[pose proof (renaming _ _ S M) as mm;rewrite observers_ren in mm;apply under;exact mm|unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite ArithmeticStampCopyUnrankedSyntax.property_ren;apply here]. }
 pose proof (all_elim G _ t all) as r;rewrite property_inst in r;exact (ArithmeticStampCopyAgreementSyntax.use G p t l k a b (select _ _ _ _ _ _ r A) A B).
Qed.
End ArithmeticStampCopyUnranked.
Print Assumptions ArithmeticStampCopyUnranked.agree.
