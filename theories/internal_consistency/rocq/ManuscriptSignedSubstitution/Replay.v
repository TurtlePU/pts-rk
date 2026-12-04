(** Rebuild the exact signed constructor after the immediately recursive
    witnesses are opened. The same number is written in both tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticClauseInvariant ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticTermTowerBounds ArithmeticPairSquaring.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptCertificateShells Require Constructors Shell.
From ManuscriptSignedSubstitution Require Export Collect Write.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Definition jobs i (a b:nat->term):=let n:=b 0 in match i with
 | EquationProgram.left _=>[Job false n(a 1)(b 2)(b 3)]
 | EquationProgram.right p=>[Job false(EquationProgram.inside p n)(a 2)(b 3)(b 4)]
 | EquationProgram.reduce=>[Job false n(a 1)(b 2)(b 3)]
 | EquationProgram.sym=>[Job true n(a 1)(b 2)(b 3)]
 | EquationProgram.trans=>[Job true n(a 1)(b 3)(b 4);Job true n(a 2)(b 4)(b 5)]
 | _=>[] end.
Definition fill i (b v:nat->term) j:=match i,j with
 |EquationProgram.left _,1|EquationProgram.reduce,1|EquationProgram.sym,1|EquationProgram.trans,1|EquationProgram.right _,2=>v 0
 |EquationProgram.trans,2=>v 1|_,_=>b j end.
Lemma natural i b v:component i(fill i b v)2=component i b 2 /\ component i(fill i b v)3=component i b 3.
Proof. destruct i;split;reflexivity. Qed.
Ltac cases i:=destruct i;repeat match goal with p:EquationProgram.parent|-_=>destruct p end.
Definition have G e i a b v:=forall j s,nth_error(jobs i a b)j=Some s->derives G(ready e s(v j)).
Lemma assembled G e i a b v(F:derives G(setup e))(key:derives G(Le(component i a 1)(e 0)))
 (regs:Workspace.small G b(e 6))(H:have G e i a b v)(O:derives G(EquationRows.rows(e 9)(Succ(e 8))(EquationProgram.syntax i b))):
 derives G(answer e(Write.tag i)(b 0)(component i a 1)(component i b 2)(component i b 3)).
Proof.
 destruct(natural i b v)as [L R];rewrite <-L,<-R.
 assert(n:fill i b v 0=b 0)by(destruct i;reflexivity);rewrite <-n at 1.
 eapply Write.install;[exact F|exact key| | | |].
 - intros j;cases i;destruct j as [|[|[|j]]];try solve[apply magnitude;[exact F|apply regs]];
   first[exact(and_left _ _ _ (H 0 _ eq_refl))|exact(and_left _ _ _ (H 1 _ eq_refl))].
 - cases i;cbn[Constructors.equation Constructors.unary_shape Constructors.binary_shape Shell.ready];repeat split;
   first[exact tt|apply ArithmeticPairSquaring.lower|eapply transitive;[apply regs|exact(raw_bound _ _ F)]|
   exact(and_right _ _ _(and_right _ _ _(H 0 _ eq_refl)))|exact(and_right _ _ _(and_right _ _ _(H 1 _ eq_refl)))].
 - cases i;cbn[EquationProgram.child EquationRows.rows fst snd];repeat first[apply eq_reflexivity|exact(and_left _ _ _(and_right _ _ _(H 0 _ eq_refl)))|exact(and_left _ _ _(and_right _ _ _(H 1 _ eq_refl)))|apply and_intro].
 - destruct i;exact O.
Qed.
Lemma jobs_ren i a b f:map(mapj(rn f))(jobs i a b)=jobs i(act(rn f)a)(act(rn f)b).
Proof. cases i;reflexivity. Qed.
Lemma component_ren i a j f:rn f(component i a j)=component i(act(rn f)a)j.
Proof. unfold component;rewrite <-ArithmeticArgumentPruning.nth_rename;cases i;cbn[EquationProgram.fields map];
 repeat rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma ext_ren e i a f:rename_formula f(EquationRows.rows(e 9)(Succ(e 8))(EquationProgram.syntax i a))=
 EquationRows.rows((act(rn f)e)9)(Succ((act(rn f)e)8))(EquationProgram.syntax i(act(rn f)a)).
Proof. cases i;cbn[EquationProgram.syntax EquationRows.rows ArithmeticClauseInvariant.formulas map fst snd rename_formula];rewrite ?fact_rename;try repeat rewrite fact_rename;reflexivity. Qed.
Theorem build G e i a b(F:derives G(setup e))(key:derives G(Le(component i a 1)(e 0)))
 (regs:Workspace.small G b(e 6))(C:forall j s,nth_error(jobs i a b)j=Some s->derives G(ticket e s))
 (O:derives G(EquationRows.rows(e 9)(Succ(e 8))(EquationProgram.syntax i b))):
 derives G(answer e(Write.tag i)(b 0)(component i a 1)(component i b 2)(component i b 3)).
Proof. eapply(gather (jobs i a b) G e _ C);intros J f m v H;rewrite answer_ren,!component_ren.
 pose proof(m _ F)as M;rewrite setup_ren in M. pose proof(m _ O)as O';rewrite ext_ren in O'.
 pose proof(m _ key)as k;cbn[rename_formula]in k;rewrite component_ren in k.
 refine(assembled J(act(rn f)e)i(act(rn f)a)(act(rn f)b)v M k (fun i=>m _ (regs i)) _ O').
 intros j s occ;rewrite <-jobs_ren,nth_error_map in occ;destruct(nth_error(jobs i a b)j)as [job|]eqn:E;try discriminate;
 injection occ as <-;exact(H j _ E).
Qed.
Print Assumptions build.
