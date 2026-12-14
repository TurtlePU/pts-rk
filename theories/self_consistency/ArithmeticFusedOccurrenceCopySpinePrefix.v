(** The left prefix h of a variable-length application spine, using only
    the literal raw application constructor. Bounded Separation allows
    induction on its applications with an arbitrary bounded predicate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticFiniteComprehension
 ArithmeticBoundedDigits ArithmeticSuccessorDeductions ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpinePrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp).
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation cap D:=(ArithmeticFiniteSetActions.capacity(Succ D)). Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition point D Z f x:=Imp(Le(app f x)D)(Imp(mem Z f)(mem Z(app f x))).
Definition closed D Z:=alls 2 D(point(up 2 D)(up 2 Z)(Var 1)(Var 0)).
Definition at_set D h t Z:=Imp(And(mem Z h)(closed D Z))(mem Z t).
Definition prefix D h t:=alls 1(cap D)(at_set(up 1 D)(up 1 h)(up 1 t)(Var 0)).
Lemma point_ren D Z f x g:rename_formula g(point D Z f x)=point(rn g D)(rn g Z)(rn g f)(rn g x).
Proof. unfold point;cbn [rename_formula];rewrite !ArithmeticFiniteSetActions.member_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma point_sub D Z f x g:subst_formula g(point D Z f x)=point(st g D)(st g Z)(st g f)(st g x).
Proof. unfold point;cbn [subst_formula];rewrite !ArithmeticFiniteSetActions.member_subst;reflexivity. Qed.
Lemma closed_ren D Z g:rename_formula g(closed D Z)=closed(rn g D)(rn g Z).
Proof. unfold closed;rewrite all_block_rename,point_ren,!up_rename;reflexivity. Qed.
Lemma closed_sub D Z g:subst_formula g(closed D Z)=closed(st g D)(st g Z).
Proof. unfold closed;rewrite block_subst,point_sub,!lifted_up;reflexivity. Qed.
Lemma at_ren D h t Z g:rename_formula g(at_set D h t Z)=at_set(rn g D)(rn g h)(rn g t)(rn g Z).
Proof. unfold at_set;cbn [rename_formula];rewrite !ArithmeticFiniteSetActions.member_rename,closed_ren;reflexivity. Qed.
Lemma at_sub D h t Z g:subst_formula g(at_set D h t Z)=at_set(st g D)(st g h)(st g t)(st g Z).
Proof. unfold at_set;cbn [subst_formula];rewrite !ArithmeticFiniteSetActions.member_subst,closed_sub;reflexivity. Qed.
Lemma prefix_ren D h t g:rename_formula g(prefix D h t)=prefix(rn g D)(rn g h)(rn g t).
Proof. unfold prefix;rewrite all_block_rename,at_ren,!up_rename;reflexivity. Qed.
Lemma prefix_sub D h t g:subst_formula g(prefix D h t)=prefix(st g D)(st g h)(st g t).
Proof. unfold prefix;rewrite block_subst,at_sub,!lifted_up;reflexivity. Qed.
Lemma prefix_bounded D h t:bounded(prefix D h t).
Proof. apply alls_bounded;unfold at_set;apply bounded_imp;[apply bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|apply alls_bounded;unfold point]|];repeat first[apply bounded_imp|apply bounded_le|apply ArithmeticBoundedDigits.digit_bounded]. Qed.
Definition read G D h t Z(B:derives G(Le Z(cap D)))(H:derives G(prefix D h t))(L:derives G(mem Z h))(R:derives G(closed D Z)):derives G(mem Z t).
Proof. pose(s:=fun _:nat=>Z);pose proof(assigned 1 G(cap D)_ s ltac:(intros;exact B) H)as r;rewrite at_sub,!assign_up in r;exact(imp_elim _ _ _ r(and_intro _ _ _ L R)). Defined.
Definition use_closed G D Z f x(C:derives G(closed D Z))(B:derives G(Le(app f x)D))(F:derives G(mem Z f)):derives G(mem Z(app f x)).
Proof. pose(s:=fun i=>nth i[x;f]Zero);assert(b:forall i,i<2->derives G(Le(s i)D))by(intros [|[|i]] n;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact B]|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact B]|lia]).
 pose proof(assigned 2 G D _ s b C)as r;rewrite point_sub,!assign_up in r;exact(imp_elim _ _ _ (imp_elim _ _ _ r B) F). Defined.
Theorem head G D h:derives G(prefix D h h).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply and_left;apply here. Qed.
Theorem append G D h f x(B:derives G(Le(app f x)D))(H:derives G(prefix D h f)):derives G(prefix D h(app f x)).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;unfold at_set,up;set(g:=fun i=>1+i).
 match goal with |-derives (?V::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G(cap D)V);pose(loc:=here K V)end.
 rewrite ArithmeticBinaryConstructors.binary_rename;pose proof(m _ B)as b;cbn [rename_formula]in b;rewrite ArithmeticBinaryConstructors.binary_rename in b.
 eapply use_closed;[eapply and_right;exact loc|exact b|eapply(read _ (rn g D)(rn g h)(rn g f)(Var 0));[apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia|pose proof(m _ H)as h0;rewrite prefix_ren in h0;exact h0|eapply and_left;exact loc|eapply and_right;exact loc]].
Qed.
Definition holds A p t:=test A p Zero Zero t Zero Zero Zero.
Definition pred A p:=holds A(ren S p)(Var 0).
Lemma pred_ren A p f:rename_formula(lift_rename f)(pred A p)=pred A(ren f p).
Proof. unfold pred,holds;rewrite ArithmeticRankedOccurrenceInduction.test_rename;apply ArithmeticRankedOccurrenceInduction.test_ext;intro i;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma pred_inst A p t:inst t(pred A p)=holds A p t.
Proof. unfold pred,holds,inst;rewrite ArithmeticRankedOccurrenceInduction.test_subst;apply ArithmeticRankedOccurrenceInduction.test_ext;intro i;apply instantiate_shift_term. Qed.
Definition book A p D Z:=ArithmeticFiniteSets.realizes(pred A p)Z(Succ D).
Lemma book_ren A p D Z f:rename_formula f(book A p D Z)=book A(ren f p)(rn f D)(rn f Z).
Proof. unfold book;rewrite ArithmeticFiniteSetActions.realizes_rename,pred_ren;reflexivity. Qed.
Definition lookup G A p D Z t(H:derives G(book A p D Z))(B:derives G(Le t D)):derives G(Iff(mem Z t)(holds A p t)).
Proof. pose proof(ArithmeticFiniteSetActions.use_member G(pred A p)Z(Succ D)t H(ArithmeticSuccessorDeductions.successor_monotone _ _ _ B))as e;rewrite pred_inst in e;exact e. Defined.
Definition segment G A p D:=forall J g f x,ext G J g->derives J(Le(app f x)(rn g D))->derives J(holds A(ren g p)f)->derives J(holds A(ren g p)(app f x)).
Definition closure G A p D Z(B:derives G(book A p D Z))(step:segment G A p D):derives G(closed D Z).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;set(g:=fun i=>2+i).
 match goal with |-derives (?old::?room::?K) _=>set(J:=old::room::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G D room);pose(mv:=fun X (h:derives G X)=>under _ old _(m _ h));pose(b:=under (room::K) old room(here K room))end.
 pose proof(mv _ B)as table;rewrite book_ren in table.
 eapply backward;[eapply lookup;[exact table|exact b]|].
 eapply(step J g(Var 1)(Var 0)mv b);eapply forward;[eapply lookup;[exact table|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact b]]|apply here].
Defined.
Theorem induction G A p D h t(B:derives G(Le h D))(C:derives G(Le t D))(H:derives G(prefix D h t))(base:derives G(holds A p h))(step:segment G A p D):derives G(holds A p t).
Proof.
 pose proof(ArithmeticFiniteSets.separation G(pred A p)(Succ D)(ArithmeticRankedOccurrenceInduction.test_bounded _ _ _ _ _ _ _ _))as sep.
 unfold ArithmeticFiniteSets.subset,ArithmeticInductionSyntax.insert in sep;rewrite pred_ren in sep.
 eapply ex_elim;[exact sep|];unfold shift_formula,holds;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 match goal with |-derives (?F::?J) _=>set(K:=F::J);pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(data:=here J F)end.
 assert(tbl:derives K(book A(ren S p)(rn S D)(Var 0)))by(eapply and_right;exact data).
 eapply forward;[eapply lookup;[exact tbl|exact(m _ C)]|].
 eapply(read K(rn S D)(rn S h)(rn S t)(Var 0));[eapply and_left;exact data|pose proof(m _ H)as r;rewrite prefix_ren in r;exact r|eapply backward;[eapply lookup;[exact tbl|exact(m _ B)]|pose proof(m _ base)as i;unfold holds in i;rewrite ArithmeticRankedOccurrenceInduction.test_rename in i;exact i]|].
 apply(closure K A(ren S p)(rn S D)(Var 0)tbl);intros K1 g f x next b prior;pose(gg:=fun i=>g(S i));pose(more:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ m next).
 assert(eq:forall i,ren g(ren S p)i=ren gg p i)by(intro i;unfold ren,gg;exact(rename_term_comp (p i) g S)).
 unfold holds in prior|-*;rewrite(ArithmeticRankedOccurrenceInduction.test_ext A _ _ _ _ _ _ _ _ eq)in prior;rewrite(ArithmeticRankedOccurrenceInduction.test_ext A _ _ _ _ _ _ _ _ eq);eapply(step K1 gg f x more);[change(derives K1(Le(app f x)(rn gg D)));unfold gg;rewrite <-(rename_term_comp D g S);exact b|exact prior].
Qed.
End ArithmeticFusedOccurrenceCopySpinePrefix.
Print Assumptions ArithmeticFusedOccurrenceCopySpinePrefix.induction.
