(** A zero-contraction pass returns the identical two trees at arbitrary
    depth. The same six-rule proof and its certificate-label row survive. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax
 ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticStrongInduction
 ArithmeticPrefixRules ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows LinkFunction Workspace.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition unchanged s h x y:=And(Eq x s)(Eq y h).
Lemma sum_zero G a b (Z:derives G(Eq(Add a b)Zero)):derives G(And(Eq a Zero)(Eq b Zero)).
Proof.
 apply and_intro. all:eapply forward;[apply arithmetic,order_zero|].
 all:eapply ArithmeticOrderDeductions.right_equality;[exact Z|first[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]].
Qed.
Lemma kept_link G V W U H d f h u v x y flag (M:derives G(table V W U H))
 (P:derives G(link V H d f h u v x y flag))(Z:derives G(Eq flag Zero)):
 derives G(unchanged (binary TApp f u)(binary TApp h v)x y).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Children _ _ M P);intros k ok op J g a m E C I O.
 destruct(PassRows.same k(compare hit))as [->|other].
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|exact(transitivity _ _ _ _ (E 7)(m _ Z))].
 - assert(K:kept k=true)by(destruct k;try reflexivity;destruct k;try reflexivity;contradiction).
   destruct(kept_character _ a op K)as [sx [sy _]];pose proof(E 5)as ex;pose proof(E 6)as ey;rewrite sx in ex;rewrite sy in ey.
   unfold unchanged;cbn [rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename;apply and_intro.
   + eapply transitivity;[apply symmetry;exact ex|apply ArithmeticBinaryConstructors.binary_equal;[exact(E 1)|exact(E 3)]].
   + eapply transitivity;[apply symmetry;exact ey|apply ArithmeticBinaryConstructors.binary_equal;[exact(E 2)|exact(E 4)]].
Qed.
Definition row V H s:=ArithmeticBoundedQuantifierBlocks.alls 5 V
 (Imp(pass(up 5 V)(up 5 H)(Var 4)(up 5 s)(Var 3)(Var 2)(Var 1)(Var 0))
 (Imp(Eq(Var 0)Zero)(unchanged(up 5 s)(Var 3)(Var 2)(Var 1)))).
Definition property V H:=row(shift_term V)(shift_term H)(Var 0).
Definition prior V H s:=ArithmeticInductionSyntax.before(property V H)s.
Lemma row_sub V H s f:subst_formula f(row V H s)=row(subst_term f V)(subst_term f H)(subst_term f s).
Proof. unfold row,pass,pass_args,unchanged;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren V H s f:rename_formula f(row V H s)=row(rn f V)(rn f H)(rn f s).
Proof. unfold row,pass,pass_args,unchanged;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_term V H s:inst s(property V H)=row V H s.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren V H f:rename_formula(lift_rename f)(property V H)=property(rn f V)(rn f H).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H s f:rename_formula f(prior V H s)=prior(rn f V)(rn f H)(rn f s).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma read_row G V H d s h x y c (R:derives G(row V H s))(P:derives G(pass V H d s h x y c))
 (Z:derives G(Eq c Zero)):derives G(unchanged s h x y).
Proof.
 pose(v:=fun i=>nth i [c;y;x;h;d] Zero).
 assert(B:forall i,i<5->derives G(Le(v i)V)).
 { intros [|[|[|[|[|i]]]]] hi;first[exact(field _ _ _ _ _ 5 P)|exact(field _ _ _ _ _ 4 P)|
   exact(field _ _ _ _ _ 3 P)|exact(field _ _ _ _ _ 2 P)|exact(field _ _ _ _ _ 0 P)|lia]. }
 pose proof(ArithmeticUniversalBlocks.assigned 5 G _ _ v B R)as Q;unfold pass,pass_args,unchanged in Q;cbn [subst_formula]in Q;
 rewrite fact_subst in Q;cbn [map subst_term]in Q;rewrite !ArithmeticLocalAssignments.assign_up in Q.
 exact(imp_elim _ _ _ (imp_elim _ _ _ Q P) Z).
Qed.
Lemma child G V H root d s h x y c (I:derives G(prior V H root))(L:derives G(Le(Succ s)root))
 (P:derives G(pass V H d s h x y c))(Z:derives G(Eq c Zero)):derives G(unchanged s h x y).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I L)as r;rewrite at_term in r;exact(read_row _ _ _ _ _ _ _ _ _ r P Z). Qed.
Lemma endpoints G s h x y s' h' x' y' (S:derives G(Eq s' s))(H:derives G(Eq h' h))
 (X:derives G(Eq x' x))(Y:derives G(Eq y' y))(I:derives G(unchanged s' h' x' y')):derives G(unchanged s h x y).
Proof. apply and_intro;[exact(transitivity _ _ _ _ (symmetry _ _ _ X)(transitivity _ _ _ _ (and_left _ _ _ I) S))|
 exact(transitivity _ _ _ _ (symmetry _ _ _ Y)(transitivity _ _ _ _ (and_right _ _ _ I) H))]. Qed.
Lemma step G V W U H d s h x y c (M:derives G(table V W U H))(I:derives G(prior V H s))
 (P:derives G(pass V H d s h x y c))(Z:derives G(Eq c Zero)):derives G(unchanged s h x y).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Tree _ _ M P);intros k ok op J f a m E C rec O.
 pose proof(m _ I)as ih;rewrite prior_ren in ih;pose proof(m _ M)as mm;rewrite table_ren in mm.
 pose(z:=transitivity _ _ _ _ (E 5)(m _ Z)).
 eapply(endpoints _ _ _ _ _ _ _ _ _ (E 1)(E 2)(E 3)(E 4));destruct k;try discriminate.
 1,2:apply and_intro;apply eq_reflexivity.
 - pose(l:=ArithmeticOrderDeductions.right_equality _ _ _ _ (E 1)(ArithmeticBinaryConstructors.second_bound J TLam(a 1)(a 2))).
   pose(B:=child _ _ _ _ _ _ _ _ _ _ ih l (rec 0 _ _ eq_refl) z).
   apply and_intro;apply ArithmeticBinaryConstructors.binary_equal;first[apply eq_reflexivity|exact(and_left _ _ _ B)|exact(and_right _ _ _ B)].
 - pose(outer:=sum_zero _ _ _ z);pose(inner:=sum_zero _ _ _ (and_right _ _ _ outer)).
   pose(l:=ArithmeticOrderDeductions.right_equality _ _ _ _ (E 1)(ArithmeticBinaryConstructors.first_bound J TApp(a 1)(a 2))).
   pose(r:=ArithmeticOrderDeductions.right_equality _ _ _ _ (E 1)(ArithmeticBinaryConstructors.second_bound J TApp(a 1)(a 2))).
   pose(F:=child _ _ _ _ _ _ _ _ _ _ ih l (rec 0 _ _ eq_refl)(and_right _ _ _ inner)).
   pose(U0:=child _ _ _ _ _ _ _ _ _ _ ih r (rec 1 _ _ eq_refl)(and_left _ _ _ inner)).
   pose(K:=kept_link _ _ _ _ _ _ _ _ _ _ _ _ _ mm (rec 2 _ _ eq_refl)(and_left _ _ _ outer)).
   apply and_intro.
   + eapply transitivity;[exact(and_left _ _ _ K)|apply ArithmeticBinaryConstructors.binary_equal;[exact(and_left _ _ _ F)|exact(and_left _ _ _ U0)]].
   + eapply transitivity;[exact(and_right _ _ _ K)|apply ArithmeticBinaryConstructors.binary_equal;[exact(and_right _ _ _ F)|exact(and_right _ _ _ U0)]].
Qed.
Lemma all_rows G V W U H (M:derives G(table V W U H)):derives G(All(property V H)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;
   [apply fact_bounded|repeat constructor]|].
 pose proof(renaming _ _ S M)as mm;rewrite table_ren in mm.
 apply all_intro,imp_intro.
 match goal with |-derives ?J _=>
 assert(ih:derives J(prior(rn S V)(rn S H)(Var 0)))by(unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here);
 pose proof(ArithmeticBoundedQuantifierBlocks.push 5 (rn S V) J _ (under _ _ _ mm))as m;
 pose proof(ArithmeticBoundedQuantifierBlocks.push 5 (rn S V) J _ ih)as i end.
 unfold ArithmeticQuantifierBlocks.raise in m,i;rewrite table_ren in m;rewrite prior_ren in i.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;eapply step;
 [apply under,under,m|apply under,under,i|apply under,here|apply here].
Qed.
Theorem no_change G V W U H d s h x y c (M:derives G(table V W U H))(P:derives G(pass V H d s h x y c))
 (Z:derives G(Eq c Zero)):derives G(unchanged s h x y).
Proof. pose proof(all_elim _ _ s (all_rows _ _ _ _ _ M))as r;rewrite at_term in r;eapply read_row;[exact r|exact P|exact Z]. Qed.
Theorem paired G V W U H d s h x y c L K TV TH n D E q T g (M:derives G(table V W U H))
 (P:derives G(pass V H d s h x y c))(Z:derives G(Eq c Zero))(B:derives G(CertificateLabels.paired L K TV TH n D E q s h T g)):
 derives G(CertificateLabels.paired L K TV TH n D E q x y T g).
Proof.
 pose proof(no_change _ _ _ _ _ _ _ _ _ _ _ M P Z)as A;apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;q;s;T;g]);[|exact(and_left _ _ _ B)].
   repeat split;first[apply eq_reflexivity|apply symmetry;exact(and_left _ _ _ A)|exact tt].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [q;h]);[|exact(and_right _ _ _ B)].
   split;[apply eq_reflexivity|split;[apply symmetry;exact(and_right _ _ _ A)|exact tt]].
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 4(Imp(table(Var 3)(Var 2)(Var 1)(Var 0))(All(property(Var 3)(Var 0)))).
Theorem uniform:derives [] sentence.
Proof. do 4 apply all_intro;apply imp_intro;eapply all_rows;apply here. Qed.
Print Assumptions uniform.
Print Assumptions paired.
