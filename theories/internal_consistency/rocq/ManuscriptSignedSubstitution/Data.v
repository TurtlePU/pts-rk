(** Actual source registers, child signed deductions and their induction
    hypotheses stay together under local existential eliminations. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticClauseInvariant ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticCallArguments ArithmeticSuccessorDeductions ArithmeticCallBounds.
From ManuscriptObservationCost Require Import Payment RowInduction.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptSignedSubstitution Require Export Replay Spec.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Definition original e j:=fact(e 1)(Succ(e 0))(opcode_of(mode j))[depth j;Collect.key j;lhs j;rhs j].
Definition current i a:=Job(Write.tag i)(a 0)(component i a 1)(component i a 2)(component i a 3).
Definition prior e j:=Spec.goal e(mode j)(depth j)(Collect.key j)(lhs j)(rhs j).
Lemma goal_ext e f b N d s t(E:forall i,e i=f i):Spec.goal e b N d s t=Spec.goal f b N d s t.
Proof. unfold Spec.goal;rewrite(E 6);f_equal;apply point_ext;intro i;unfold RoundLogic.mapped;rewrite E;reflexivity. Qed.
Lemma goal_ren e b N d s t f:rename_formula f(Spec.goal e b N d s t)=Spec.goal(act(rn f)e)b(rn f N)(rn f d)(rn f s)(rn f t).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,goal_sub,!ArithmeticSubstitutionComposition.term_variables.
 apply goal_ext;intro;apply ArithmeticSubstitutionComposition.term_variables. Qed.
Definition evidence e j:=And(original e j)(prior e j).
Lemma evidence_ren e j f:rename_formula f(evidence e j)=evidence(act(rn f)e)(mapj(rn f)j).
Proof. unfold evidence,original,prior;cbn[rename_formula];rewrite fact_rename,goal_ren;reflexivity. Qed.
Record data G e i a:Type:=Data{
 funded:derives G(setup e);
 top:derives G(original e(current i a));
 syntax:derives G(EquationRows.rows(e 3)(Succ(e 2))(EquationProgram.syntax i a));
 subproof:forall j q,nth_error(jobs i a a)j=Some q->derives G(evidence e q)
}.
Arguments funded {_ _ _ _} _. Arguments top {_ _ _ _} _. Arguments syntax {_ _ _ _} _. Arguments subproof {_ _ _ _} _ _ _ _.
Lemma copied G e i a J f(m:ArithmeticSourceModelWitnesses.extends G J f)(D:data G e i a):data J(act(rn f)e)i(act(rn f)a).
Proof. constructor.
 - pose proof(m _ (funded D))as M;rewrite setup_ren in M;exact M.
 - pose proof(m _ (top D))as x;unfold original,current in x|-*;cbn[mode depth Collect.key lhs rhs]in *;
   rewrite fact_rename in x;cbn[map]in x;rewrite !component_ren in x;exact x.
 - pose proof(m _ (syntax D))as x.
   assert(R:forall v h, rename_formula f(EquationRows.rows h(Succ v)(EquationProgram.syntax i a))=
   EquationRows.rows(rn f h)(Succ(rn f v))(EquationProgram.syntax i(act(rn f)a))).
   { intros;cases i;cbn[EquationProgram.syntax EquationRows.rows ArithmeticClauseInvariant.formulas map fst snd rename_formula];rewrite ?fact_rename;try repeat rewrite fact_rename;reflexivity. }
   rewrite R in x;exact x.
 - intros j s occ;rewrite <-jobs_ren,nth_error_map in occ;destruct(nth_error(jobs i a a)j)as [q|]eqn:E;try discriminate;injection occ as <-.
   pose proof(m _ (subproof D j _ E))as x;rewrite evidence_ren in x;exact x.
Qed.
Lemma old_key G e i a (D:data G e i a):derives G(Le(component i a 1)(e 0)).
Proof. exact(Payment.within _ _ _ _ _ 1(top D)). Qed.
Lemma old_depth G e i a n(D:data G e i a)(E:derives G(Eq(a 0)(Succ n))):derives G(Le n(e 0)).
Proof. apply ArithmeticCallBounds.forget_successor;eapply left_equality;[exact E|exact(Payment.within _ _ _ _ _ 0(top D))]. Qed.
Lemma recursive G e i a j q n k z x y(D:data G e i a)(hit:nth_error(jobs i a a)j=Some q)
 (E:derives G(Eq(depth q)(Succ n)))(A:derives G(active e n k z))(L:derives G(cut e k z(lhs q)x))(R:derives G(cut e k z(rhs q)y)):
 derives G(answer e(mode q)n(Collect.key q)x y).
Proof. eapply Spec.read;[exact(and_right _ _ _(subproof D j _ hit))| |exact E|exact A|exact L|exact R].
 eapply transitive;[exact(Payment.within _ _ _ _ _ 0(and_left _ _ _(and_right _ _ _ A)))|exact(get _ _ compact_cuts(funded D))]. Qed.
Lemma scopes G e j(F:derives G(setup e))(r:derives G(original e j)):derives G(pair(e 4)(e 5)(depth j)(lhs j)(rhs j)).
Proof. exact(Scopes.from_row G e(mode j)_ _ _ _(get _ _ six0 F)(get _ _ old F)r). Qed.
