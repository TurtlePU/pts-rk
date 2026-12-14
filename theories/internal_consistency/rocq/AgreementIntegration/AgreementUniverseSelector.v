(** First-grade observation of the literal erase_sort universe. The tuple
    has marker sort 1 and two dummy sorts in its last slots. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticOrderDeductions ArithmeticRawSubstitutionModelSyntax ArithmeticScopeConstructors ArithmeticBinaryConstructors
 ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticContextInsertionSyntax.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSelectorEvaluation AgreementSelectorBeta AgreementSelectorTails AgreementSelectorPath
 AgreementChurchSelector AgreementSelectorScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sel1:=(AgreementChurchSelector.selector first_grade).
Local Abbreviation marker:=(sort(nc 1)).
Local Abbreviation third:=(sort(nc 3)).
Local Abbreviation body a:=(spine(var(nc 0))marker(sort a)third dummy dummy).
Definition registers n a i:=nth i [n;a] Zero.
Section Read.
Variables (G:list formula)(B S W R V K D n a g:term).
Context (sm:derives G(model B S(Succ B)))(lg:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)K))
 (inc:derives G(Le B W))(subroom:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(room:derives G(Le(tier 11 W)V))
 (regs:Workspace.small G(registers n a)D)(alloc:derives G(Le(Workspace.price D)B))(digits:derives G(Le(scope_width 5)B))
 (rank:derives G(fact S(Succ B)Natural[a;g])).
Local Definition p:=registers n a.
Local Abbreviation raw t:=(scope S B n t).
Local Definition nat0 i (h:code_size(encode_nat i)<=5):=natural_row G 5 B S sm digits i h.
Local Definition app_scope k t u (h:ArithmeticTermTowerBounds.height(invoke Scope[k;ap t u])<=256)
 (l:derives G(scope_at B S p k t))(r:derives G(scope_at B S p k u)):derives G(scope_at B S p k(ap t u)).
Proof.
 pose(addr:=AgreementSelectorScope.head G B D p regs alloc _ _ h);unfold scope_at,ap in addr|-*;rewrite ArithmeticContextInsertionSyntax.binary_subst in addr|-*.
 exact(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ sm l r addr).
Qed.
Local Ltac cost:=vm_compute;lia.
Local Ltac number:=first[exact rank|match goal with |-derives _ (fact _ _ Natural[subst_term _ (nc ?i);_])=>
 unfold nc;rewrite subst_lit;exact(nat0 i ltac:(cost))end].
Local Ltac scoped:=first[
 apply(sc_lam G B S D p sm regs alloc);[cost|scoped|scoped]|
 apply app_scope;[cost|scoped|scoped]|
 eapply(sc_leaf G B S D p sm regs alloc _ false);[cost|number|apply eq_reflexivity]|
 eapply(sc_leaf G B S D p sm regs alloc _ true);[cost|number|repeat apply ArithmeticSuccessorDeductions.successor_monotone;apply zero]].
Local Ltac scope_template t:=change(derives G(scope_at B S p(Var 0)t));scoped.
Definition selector_scope:derives G(raw sel1).
Proof. scope_template (sel 5 3). Qed.
Local Definition carried t (h:derives G(raw t)):=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc sm lg h.
Local Definition numeral_row i h:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc sm lg(nat0 i h).
Local Definition step b u x (t:derives G(raw(lam dummy b)))(v:derives G(raw u))(d:determines G R W Zero u b x):=
 begin_beta G V K W n dummy b u x (beta _ _ _ _ _ _ _ _ _ _ _ _ sm lg six inc subroom
 (transitive _ _ _ _ (tiers _ _ 1 11 ltac:(lia))room)t v d).
Theorem projected:paid G V K W 11 Tree n(ap(universe a)sel1)(sort a).
Proof.
 assert(whole:derives G(raw(universe a)))by(scope_template (universe(Var 1))).
 assert(m:derives G(raw marker))by(scope_template (sort(nc 1))).
 assert(hi:derives G(raw(sort a)))by(scope_template (sort(Var 1))).
 assert(th:derives G(raw third))by(scope_template (sort(nc 3))).
 assert(du:derives G(raw dummy))by(scope_template dummy).
 assert(s1:derives G(raw(sel 4 3)))by(scope_template (sel 4 3)).
 assert(s2:derives G(raw(dots 3(sort a))))by(scope_template (dots 3(sort(Var 1)))).
 assert(s3:derives G(raw(dots 2(sort a))))by(scope_template (dots 2(sort(Var 1)))).
 assert(s4:derives G(raw(dots 1(sort a))))by(scope_template (dots 1(sort(Var 1)))).
 assert(opening:determines G R W Zero sel1(body a)(spine sel1 marker(sort a)third dummy dummy)).
 { unfold spine,dummy;repeat first[apply app_map;[exact lg| |]|apply sort_map,lg|apply selected_map;[exact lg|exact(numeral_row 0 ltac:(cost))]]. }
 pose(z:=step _ _ _ whole selector_scope opening).
 pose(c0:=step _ _ _ selector_scope m (ignored 4 _ _ _ 0 _ 3 ltac:(lia)lg(numeral_row 3 ltac:(cost)))).
 pose(c1:=step _ _ _ s1 hi (choose_sort 3 _ _ _ 0 _ 3 ltac:(lia)lg(numeral_row 3 ltac:(cost)))).
 pose(c2:=step _ _ _ s2 th (constant 2 _ _ _ _ _ a lg)).
 pose(c3:=step _ _ _ s3 du (constant 1 _ _ _ _ _ a lg)).
 pose(c4:=step _ _ _ s4 du (sort_map _ _ _ _ _ a lg)).
 pose(push:=operator G W R V K n 11 six room).
 pose(one:=single G W R V K n 11 six room).
 pose(tie:=join G W R V K n 11 six room).
 pose(g1:=carried _ hi);pose(g2:=carried _ th);pose(g3:=carried _ du).
 pose(b0:=push 1 _ _ _ ltac:(lia)c0 g1);pose(b1:=push 2 _ _ _ ltac:(lia)b0 g2).
 pose(b2:=push 3 _ _ _ ltac:(lia)b1 g3);pose(b3:=push 4 _ _ _ ltac:(lia)b2 g3).
 pose(d0:=push 1 _ _ _ ltac:(lia)c1 g2);pose(d1:=push 2 _ _ _ ltac:(lia)d0 g3);pose(d2:=push 3 _ _ _ ltac:(lia)d1 g3).
 pose(f0:=push 1 _ _ _ ltac:(lia)c2 g3);pose(f1:=push 2 _ _ _ ltac:(lia)f0 g3).
 pose(j1:=tie 2 6 _ _ _ ltac:(cbn;lia)(one 1 _ _ ltac:(lia)z)(one 5 _ _ ltac:(lia)b3)).
 pose(j2:=tie 7 5 _ _ _ ltac:(cbn;lia)j1(one 4 _ _ ltac:(lia)d2)).
 pose(j3:=tie 8 4 _ _ _ ltac:(cbn;lia)j2(one 3 _ _ ltac:(lia)f1)).
 pose(j4:=tie 9 3 _ _ _ ltac:(cbn;lia)j3(one 2 _ _ ltac:(lia)(push 1 _ _ _ ltac:(lia)c3 g3))).
 exact(tie 10 2 _ _ _ ltac:(cbn;lia)j4(one 1 _ _ ltac:(lia)c4)).
Qed.
End Read.
Print Assumptions projected.
