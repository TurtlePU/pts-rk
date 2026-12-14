(** Compare the independent left typing with the full tag on the explicit
    abstraction/application proof, then use the observed physical beta cut. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBeta Require Cut Selected Head.
From ManuscriptAnnotatedEquality Require Clock.
From ManuscriptFinalConv Require Evidence.
From ManuscriptMeasuredBeta Require Rows.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rr:=RuleStorage.ready.
Local Abbreviation red:=SignedRows.redex.
Definition la (a:env) d f b A ma t mt i:=nth i [RuleGraph.label RuleGraph.abstraction(Rows.lambda a);
 a 0;a 1;a 4;a 5;a 6;a 8;a 9;d;f;b;A;ma;t;mt]Zero.
Definition ap (a:env)d f b q fn ml u mu i:=nth i[Rows.left a;a 0;a 1;a 4;a 5;Rows.subject a;a 7;
 Head.lam a d f b;q;fn;ml;u;mu]Zero.
Theorem from_tags G (t:env) tags a d f b q A ma s ms u mu left out n z U P X K
 (c:=Rows.root a d f b q)(world:Agreement.trace G t tags)(cap:le G c(t 8))
 (guard:derives G(RuleGraph.guard(t 20)(t 21)RuleGraph.beta a))(four:derives G(Rows.ports(t 20)(t 21)a d f b q))
 (domain:rr G(t 0)tags d A ma)(body:rr G(t 0)tags b s ms)(arg:rr G(t 0)tags q u mu)
 (num:derives G(row(t 0)(t 1)Natural[a 0;n]))
 (lhs:Agreement.occurrence G t tags(a 0)(a 1)(red(a 4)(a 6)(a 7))left)
 (rhs:Agreement.occurrence G t tags(a 0)(a 1)(a 13)out)
 (dst:derives G(model U P(Succ U)))(recv:derives G(TypingProgram.model X P(Succ U)K))
 (digit:derives G(Clock.mark t c z))(uw:le G z U)(xw:le G z X):
 derives G(Evidence.packet X K z n left out).
Proof.
 pose(root:=Head.write G t tags a d f b q world cap guard four).
 destruct root as [lpay tree measure hpay].
 pose(lam_regs:=la a d f b A ma s ms).
 pose(tg:=Agreement.tagger _ _ _ world).
 assert(kids:RuleStorage.previous G(t 0)tags SubjectTags.lambda_case lam_regs)by exact(domain,body).
 pose(fn:=RuleStorage.seal G(t 0)tags SubjectTags.lambda_case lam_regs tg lpay kids).
 pose(app_regs:=ap a d f b q (SubjectTags.data SubjectTags.lambda_case lam_regs)
    (SubjectTags.marks SubjectTags.lambda_case lam_regs)u mu).
 assert(sites:RuleStorage.previous G(t 0)tags SubjectTags.application_case app_regs)by exact(fn,arg).
 pose(parent:=RuleStorage.seal G(t 0)tags SubjectTags.application_case app_regs tg(Payment.within _ _ _ _ _ 0 tree)sites).
 pose(canonical:=Agreement.Occurrence G t tags(a 0)(a 1)(red(a 4)(a 6)(a 7))(red A s u)
   (Head.app a d f b q)(a 12)(SubjectTags.marks SubjectTags.application_case app_regs)(Head.height d f b q)
   tree(RuleStorage.present _ _ _ _ _ _ parent)measure hpay).
 pose(shape:=Agreement.wires _ _ _ _ _ _ _ _ _ world num lhs canonical).
 pose(full:=Cut.from_ports _ _ _ _ _ _ _ _ _ _ _ _ _ world cap guard four
   (RuleStorage.present _ _ _ _ _ _ arg)(RuleStorage.present _ _ _ _ _ _ body)rhs).
 exact(Selected.at_cut G t tags(a 0)(a 1)_ _ left out A s u n U P X K z world num lhs rhs dst recv
   (Clock.positive G t c 2304 z ltac:(vm_compute;lia)(Agreement.entry _ _ _ world)cap digit)uw xw shape full).
Qed.
Print Assumptions from_tags.
