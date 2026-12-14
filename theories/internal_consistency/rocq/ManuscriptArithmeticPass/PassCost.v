(** Every row charges at most the original full input code many beta
    contractions, independently of the carriers or intermediate outputs. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticTreeCodes
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticBinaryConstructors ArithmeticCallBounds
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticUniversalBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticDomainDeductions ArithmeticPrefixRules ArithmeticSuccessorDeductions.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows PassStep Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition row V H s:=ArithmeticBoundedQuantifierBlocks.alls 5 V
 (Imp (pass (up 5 V)(up 5 H)(Var 4)(up 5 s)(Var 3)(Var 2)(Var 1)(Var 0))(Le(Var 0)(up 5 s))).
Definition property V H:=row(shift_term V)(shift_term H)(Var 0).
Definition prior V H s:=ArithmeticInductionSyntax.before (property V H) s.
Lemma row_sub V H s f:subst_formula f(row V H s)=row(subst_term f V)(subst_term f H)(subst_term f s).
Proof. unfold row,pass,pass_args;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren V H s f:rename_formula f(row V H s)=row(rn f V)(rn f H)(rn f s).
Proof. unfold row,pass,pass_args;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_term V H s:inst s(property V H)=row V H s.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma property_ren V H f:rename_formula(lift_rename f)(property V H)=property(rn f V)(rn f H).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H s f:rename_formula f(prior V H s)=prior(rn f V)(rn f H)(rn f s).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,property_ren;reflexivity. Qed.
Lemma read_row G V H d s h x y c (R:derives G(row V H s))(P:derives G(pass V H d s h x y c)):derives G(Le c s).
Proof. pose(v:=fun i=>nth i [c;y;x;h;d] Zero).
 assert(B:forall i,i<5->derives G(Le(v i)V)).
 { intros [|[|[|[|[|i]]]]] hi;first [exact(field _ _ _ _ _ 5 P)|exact(field _ _ _ _ _ 4 P)|
   exact(field _ _ _ _ _ 3 P)|exact(field _ _ _ _ _ 2 P)|exact(field _ _ _ _ _ 0 P)|lia]. }
 pose proof(ArithmeticUniversalBlocks.assigned 5 G _ _ v B R)as Q;unfold pass,pass_args in Q;cbn [subst_formula] in Q;
 rewrite fact_subst in Q;cbn [map subst_term] in Q;rewrite !ArithmeticLocalAssignments.assign_up in Q;exact(imp_elim _ _ _ Q P). Qed.
Definition child G V H root d s h x y c (I:derives G(prior V H root))(L:derives G(Le(Succ s)root))
 (P:derives G(pass V H d s h x y c)):derives G(Le c s).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I L)as R;rewrite at_term in R;exact(read_row _ _ _ _ _ _ _ _ _ R P). Qed.
Lemma application_charge G f u c e flag (F:derives G(Le c f))(U:derives G(Le e u))(L:derives G(Le flag(Succ Zero))):
 derives G(Le(Add flag(Add e c))(binary TApp f u)).
Proof.
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,L|].
 eapply left_equality;[apply symmetry;apply ArithmeticSuccessorDeductions.left_successor|].
 eapply left_equality;[apply successor,symmetry,ArithmeticAdditionOrder.left_zero|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;
    eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,U|apply ArithmeticAdditionOrder.right_monotone,F]|].
 eapply left_equality;[apply successor,ArithmeticAdditionOrder.commutative|].
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 unfold ArithmeticTreeCodes.pair_term;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply transitive;[|apply ArithmeticPairDeductions.tag_margin].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticPairDeductions.square_lower.
Qed.
Lemma step G V W U H d s h x y c (M:derives G(table V W U H))
 (I:derives G(prior V H s))(P:derives G(pass V H d s h x y c)):derives G(Le c s).
Proof. eapply (inspect _ _ _ _ _ Tree _ _ M P);intros k ok op J f a m E guard rec ext.
 pose proof(m _ I)as ih;rewrite prior_ren in ih. pose proof(m _ M)as mm;rewrite table_ren in mm.
 pose(hd:=E 1);pose(cnt:=E 5).
 destruct k;try discriminate;eapply left_equality;[exact cnt| |exact cnt| |exact cnt| |exact cnt|].
 - apply zero.
 - apply zero.
 - pose(l:=right_equality _ _ _ _ hd (ArithmeticBinaryConstructors.second_bound J TLam (a 1)(a 2))).
   eapply transitive;[exact(child _ _ _ _ _ _ _ _ _ _ ih l (rec 0 _ _ eq_refl))|apply ArithmeticCallBounds.forget_successor,l].
 - pose(l:=right_equality _ _ _ _ hd (ArithmeticBinaryConstructors.first_bound J TApp (a 1)(a 2))).
   pose(r:=right_equality _ _ _ _ hd (ArithmeticBinaryConstructors.second_bound J TApp (a 1)(a 2))).
   eapply right_equality;[exact hd|apply application_charge].
   + exact(child _ _ _ _ _ _ _ _ _ _ ih l (rec 0 _ _ eq_refl)).
   + exact(child _ _ _ _ _ _ _ _ _ _ ih r (rec 1 _ _ eq_refl)).
   + exact(PassStep.limit_flag _ _ _ _ _ _ _ _ _ _ _ _ _ mm (rec 2 _ _ eq_refl)).
Qed.
Lemma row_step G V W U H s (M:derives G(table V W U H))(I:derives G(prior V H s)):derives G(row V H s).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 V _ _ M)as m;unfold ArithmeticQuantifierBlocks.raise in m;rewrite table_ren in m.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 V _ _ I)as i;unfold ArithmeticQuantifierBlocks.raise in i;rewrite prior_ren in i.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply step;[apply under;exact m|apply under;exact i|apply here]. Qed.
Theorem all_costs G V W U H (M:derives G(table V W U H)):derives G(All(property V H)).
Proof. apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_le]|].
 pose proof(renaming _ _ S M)as m;rewrite table_ren in m;apply all_intro,imp_intro;eapply row_step;[apply under;exact m|].
 unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite property_ren;apply here. Qed.
Theorem contraction_bound G V W U H d s h x y c (M:derives G(table V W U H))
 (P:derives G(pass V H d s h x y c)):derives G(Le c s).
Proof. pose proof(all_elim _ _ s (all_costs _ _ _ _ _ M))as R;rewrite at_term in R;exact(read_row _ _ _ _ _ _ _ _ _ R P). Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 4 (Imp(table(Var 3)(Var 2)(Var 1)(Var 0))(All(property(Var 3)(Var 0)))).
Theorem uniform:derives [] sentence.
Proof. do 4 apply all_intro;apply imp_intro;eapply all_costs;apply here. Qed.
