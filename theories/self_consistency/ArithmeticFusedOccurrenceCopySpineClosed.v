(** A table-independent bounded predicate for a raw variable-headed
    spine. Every genuine variable or application extension obtains it
    internally. A term certified this way cannot be a lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticFiniteSetActions ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyVariableSpine
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineClosed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyVariableSpine.model. Local Abbreviation row:=ArithmeticFusedOccurrenceCopyVariableSpine.row. Local Abbreviation cap:=ArithmeticFusedOccurrenceCopyVariableSpine.cap.
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Definition point D t Z:=Imp(model D Z)(row D Z t).
Definition inert D t:=alls 1(cap D)(point(up 1 D)(up 1 t)(Var 0)).
Lemma cap_ren D f:rn f(cap D)=cap(rn f D).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticFusedOccurrenceCopyVariableSpine.key_ren;reflexivity. Qed.
Lemma cap_sub D f:st f(cap D)=cap(st f D).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ArithmeticFusedOccurrenceCopyVariableSpine.key_sub;reflexivity. Qed.
Lemma point_ren D t Z f:rename_formula f(point D t Z)=point(rn f D)(rn f t)(rn f Z).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_ren,ArithmeticFusedOccurrenceCopyVariableSpine.row_ren;reflexivity. Qed.
Lemma point_sub D t Z f:subst_formula f(point D t Z)=point(st f D)(st f t)(st f Z).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyVariableSpine.model_sub,ArithmeticFusedOccurrenceCopyVariableSpine.row_sub;reflexivity. Qed.
Lemma inert_ren D t f:rename_formula f(inert D t)=inert(rn f D)(rn f t).
Proof. unfold inert;rewrite all_block_rename,cap_ren,point_ren,!up_rename;reflexivity. Qed.
Lemma inert_sub D t f:subst_formula f(inert D t)=inert(st f D)(st f t).
Proof. unfold inert;rewrite block_subst,cap_sub,point_sub,!lifted_up;reflexivity. Qed.
Lemma inert_bounded D t:bounded(inert D t).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Definition intro G D t(go:forall K f Z,ext G K f->derives K(Le Z(cap(rn f D)))->derives K(model(rn f D)Z)->derives K(row(rn f D)Z(rn f t))):derives G(inert D t).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;set(f:=fun i=>1+i);eapply(go _ f(Var 0));[apply ArithmeticSourceModelWitnesses.under_block| |apply here];rewrite <-cap_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia. Defined.
Definition at_table G D t Z(B:derives G(Le Z(cap D)))(M:derives G(model D Z))(H:derives G(inert D t)):derives G(row D Z t).
Proof. pose(s:=fun _:nat=>Z);pose proof(assigned 1 G(cap D)_ s ltac:(intros;exact B) H)as a;rewrite point_sub,!assign_up in a;exact(imp_elim _ _ _ a M). Defined.
Definition fresh G D X(go:forall K f Z,ext G K f->derives K(Le Z(cap(rn f D)))->derives K(model(rn f D)Z)->derives K(rename_formula f X)):derives G X.
Proof. eapply(ArithmeticBoundedQuantifierBlocks.eliminate 1(cap D)G(model(shift_term D)(Var 0)));[|exact(ArithmeticFusedOccurrenceCopyVariableSpine.fresh G D)].
 unfold raise;eapply(go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|rewrite <-cap_ren;apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia|apply here]. Defined.
Theorem variable G D c(B:derives G(Le(var c)D)):derives G(inert D(var c)).
Proof. apply intro;intros K f Z mv _ M;pose proof(mv _ B)as b;cbn [rename_formula]in b;rewrite ArithmeticArgumentPruning.unary_rename in b|-*;exact(ArithmeticFusedOccurrenceCopyVariableSpine.variable_at K(rn f D)Z(rn f c)M b). Qed.
Theorem application G D t u(B:derives G(Le(app t u)D))(I:derives G(inert D t)):derives G(inert D(app t u)).
Proof. apply intro;intros K f Z mv room M;pose proof(mv _ B)as b;cbn [rename_formula]in b;rewrite ArithmeticBinaryConstructors.binary_rename in b|-*.
 eapply ArithmeticFusedOccurrenceCopyVariableSpine.application_at;[exact M|exact b|eapply at_table;[exact room|exact M|rewrite <-inert_ren;exact(mv _ I)]]. Qed.
Theorem no_lambda_row G D Z x y(M:derives G(model D Z))(H:derives G(row D Z(lam x y))):derives G Bot.
Proof. eapply(ArithmeticFusedOccurrenceCopyVariableSpine.open_row G D Z(lam x y)Bot M H);[intros K f c mv h|intros K f a b mv h child];rewrite ArithmeticBinaryConstructors.binary_rename in h;eapply ArithmeticTreeDeductions.unary_distinct;[|exact h| |exact h];discriminate. Qed.
Theorem no_lambda G D t(H:derives G(inert D t)):derives G(Not(shape true t)).
Proof. apply imp_intro;eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 t);[|apply here];unfold raise.
 match goal with |-derives (?F::?K) _=>pose(f:=fun i=>2+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 2(shape true t::G)t F);pose(a:=here K F);pose proof(m _ (under _ _ _ H))as live end.
 rewrite inert_ren in live;eapply(fresh _ (rn f D));intros J g Z mv B M.
 pose proof(mv _ live)as l;rewrite inert_ren in l;pose proof(mv _ a)as eq;unfold ArithmeticFusedOccurrenceCopyHead.point,up in eq;cbn [rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 eapply no_lambda_row;[exact M|eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;[exact eq|exact(at_table J _ _ Z B M l)]].
Qed.
End ArithmeticFusedOccurrenceCopySpineClosed.
Print Assumptions ArithmeticFusedOccurrenceCopySpineClosed.no_lambda.
