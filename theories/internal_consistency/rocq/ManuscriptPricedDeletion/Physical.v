(** Select and price one proof on the actual full and label cut outputs.
    The input checker widths are arbitrary. Only the displayed wire bounds
    and the two processed proof prices are charged to the trace. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticDomainSyntax
 ArithmeticArgumentPruning ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptReachSetup Require Models Standalone.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachPrincipal Require PhysicalCuts.
From ManuscriptPricedDeletion Require Inputs Pick SmallTable Leaves.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation cut:=Computation.cut.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition consume G (a:env) B X S d h Z:=forall J f,moves G J f->forall p q,
 Models.receiver J p->derives J(Pick.pair p(act f a)q)->
 derives J(Layout.cut p(rn f(a 11))(rn f(a 8))(rn f(a 15)))->
 derives J(Rewrite.row(rn f X)(rn f S)(rn f B)(rn f(a 10))(rn f(a 5))q)->
 le J q(Double.ceiling(Double.score(rn f d)(rn f h)))->derives J(rename_formula f Z).

Theorem from_cuts G W R V H L K CW CR k a tail B F X S d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (cs:derives G(cut CW CR(a 11)(a 6)(a 13)))(cm:derives G(cut CW CR(a 12)(a 7)(a 14)))
 (ct:derives G(cut CW CR(a 11)(a 8)(a 15)))(shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))
 (s:le G(a 13)B)(l:le G(a 14)B)(t:le G(a 15)B)(budget:SmallTable.budget G F X S B(a 10)(a 5)d h)
 (use:consume G a B X S d h Z):derives G Z.
Proof.
 assert(cuts:derives G(Computation.old_cuts CW CR a))by exact(and_intro _ _ _ cs(and_intro _ _ _ cm ct)).
 eapply(Standalone.prepare G(Inputs.seed W V L CW F)Z).
 intros J f m p mid paid layout bank src dst.
 pose proof(m _ body)as b;rewrite Computation.old_body_ren in b.
 pose proof(m _ operand)as u;rewrite Computation.old_operand_ren in u.
 pose proof(m _ cuts)as cutrows;rewrite Computation.old_cuts_ren in cutrows.
 pose proof(m _ raw)as rw;rewrite model_rename in rw.
 pose proof(m _ shape)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 pose(bill:=Pick.move _ _ _ _ _ _ _ _ _ _ _ m budget).
 destruct(Inputs.select J p _ (rn f W)(rn f R)(rn f V)(rn f H)(rn f L)(rn f K)(rn f CW)(rn f CR)k
   (act f a)(rn f tail)(rn f B)(rn f F)(rn f X)(rn f S)(rn f d)(rn f h)
   (Models.move _ _ _ _ _ _ _ _ _ m source)b u rw cutrows key (m _ s)(m _ l)(m _ t)bill
   paid layout bank src dst)as [chosen family].
 eapply(Pick.read J p(act f a)(rn f B)(rn f F)(rn f X)(rn f S)(rn f d)(rn f h)_ bill chosen).
 intros I g mv q pair trace limit;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mv _ family)as cls;unfold Layout.cut in cls;rewrite fact_rename in cls.
 apply(use I _ (Supply.join _ _ _ _ _ m mv)(act g p)q).
 - exact(Models.move _ _ _ _ _ _ _ _ _ mv dst).
 - unfold Pick.pair,mapped in pair|-*;rewrite !rename_term_comp in pair;exact pair.
 - unfold Layout.cut,mapped in *;cbn [List.map rn]in cls;rewrite !rename_term_comp in cls;exact cls.
 - unfold mapped in trace;rewrite !rename_term_comp in trace;exact trace.
 - rewrite !rename_term_comp in limit;exact limit.
Qed.

Theorem from_link G W R V H L K CW CR PW PH degree annotation k a tail B F X S d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))
 (hit:derives G(DegreeProgram.link PW PH degree(TypingProgram.lam(a 3)(a 6))(TypingProgram.lam annotation(a 7))
  (a 11)(a 12)(a 13)(a 14)(Succ Zero)))
 (ct:derives G(cut CW CR(a 11)(a 8)(a 15)))(shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))
 (s:le G(a 13)B)(l:le G(a 14)B)(t:le G(a 15)B)(budget:SmallTable.budget G F X S B(a 10)(a 5)d h)
 (use:consume G a B X S d h Z):derives G Z.
Proof.
 pose(rows:=PhysicalCuts.from_link G PW PH CW CR CW CR degree _ _ _ _ _ _ (a 3)(a 6)annotation(a 7)
  raw raw(reflexive _ _)pass hit(eq_reflexivity _ _)(eq_reflexivity _ _)).
 exact(from_cuts G W R V H L K CW CR k a tail B F X S d h Z source body operand raw
  (and_left _ _ _ rows)(and_right _ _ _ rows)ct shape s l t budget use).
Qed.
Print Assumptions from_cuts.
Print Assumptions from_link.
