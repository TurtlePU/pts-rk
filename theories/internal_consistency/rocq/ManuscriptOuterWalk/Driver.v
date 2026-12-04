(** Bounded course-of-values induction on the stored original typing key.
    Each instantiation ranges over any old labeled row and any matching pass. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock ArithmeticDiscreteOrder.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptProbeTelescope Require ClockEquality.
From ManuscriptHitSite Require Physical.
From ManuscriptPositiveRouting Require Import HitTyping Settings Recursion RoundBudget.
From ManuscriptOuterWalk Require Answer Schema Rules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
Definition task e (b:env) h x y c:=Schema.task e(b 3)(b 0)(b 1)(b 2)(b 4)h(b 5)(b 6)x y c.
Definition template:=task(fun i=>Var(11+i))Var(Var 7)(Var 8)(Var 9)(Var 10).
Lemma literal e b h x y c:value 7 template(fields[h;x;y;c]e)b=task e b h x y c.
Proof.
 unfold value,template,task,Schema.task,HitTyping.incoming,HitTyping.pass,CertificateLabels.paired,
 CertificateLabels.row,GradeInduction.typed,DegreeProgram.pass;cbn [subst_formula];rewrite !fact_subst,Answer.result_sub;reflexivity.
Qed.
Lemma change G e a b h x y c (eqs:forall j,j<7->derives G(Eq(a j)(b j)))
 (old:derives G(task e a h x y c)):derives G(task e b h x y c).
Proof. rewrite <-literal in old|-*;exact(ClockEquality.transfer _ _ _ _ _ _ eqs old). Qed.

Theorem positive (handle:forall k,In k types->Rules.positive k) G e q n D E s h T g x y c
 (M:derives G(models e))(fund:derives G(RoundBudget.funding e))(ih:derives G(Schema.past e q))
 (pair:derives G(incoming e n D E q s h T g))(pass0:derives G(pass e s h x y c))
 (pos:derives G(Le(Succ Zero)c)):derives G(Answer.result e n D E q s x y T g).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family (old_typing _ _ M)(and_left _ _ _ pair)).
 intros k hk J f a mv F kids raw. pose(ee:=act f e);pose(b:=Rules.head k a).
 pose proof(mv _ M)as mm;rewrite models_ren in mm.
 pose proof(mv _ fund)as ff;rewrite Physical.funds_ren in ff.
 pose proof(mv _ ih)as past;rewrite Schema.past_ren in past.
 assert(prior:derives J(Schema.past ee(b 3))).
 { apply(ArithmeticPrefixRules.restrict _ _ _ _ past);eapply left_equality;[apply symmetry;exact(F 3)|apply reflexive]. }
 assert(literal_task:derives J(task ee b(rn f h)(rn f x)(rn f y)(rn f c))).
 { do 2 apply imp_intro. apply(handle k hk _ ee a (rn f h)(rn f x)(rn f y)(rn f c));try solve [do 2 apply under;assumption].
   - apply under,here.
   - apply here.
   - intros i op ys at0;do 2 apply under;exact(kids _ _ _ at0).
   - intros i op ys at0;do 2 apply under;exact(raw _ _ _ at0).
   - do 2 apply under;exact(mv _ pos). }
 pose(aligned:=change _ ee b (fun i=>rn f(nth i[n;D;E;q;s;T;g]Zero)) _ _ _ _
   (fun i _=>F i)literal_task).
 pose proof(mv _ pair)as opened;rewrite incoming_ren in opened.
 pose proof(mv _ pass0)as moved;rewrite pass_ren in moved.
 rewrite Answer.result_ren;exact(imp_elim _ _ _(imp_elim _ _ _ aligned opened)moved).
Qed.
Definition shared:=And(models Var)(RoundBudget.funding Var).
Lemma advance (zero_case:Rules.unchanged)(handle:forall k,In k types->Rules.positive k)
 G e q b (context:derives G(subst_formula e shared))(past:derives G(Schema.past e q)):
 derives G(instance 10 Schema.schema b e q Var).
Proof.
 unfold shared in context;cbn [subst_formula]in context;rewrite models_sub,RoundBudget.fund_sub in context.
 rewrite Schema.matrix;do 2 apply imp_intro.
 pose(m:=and_left _ _ _ context);pose(fund:=and_right _ _ _ context).
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete _ Zero (Var 9)(zero _ _))| |].
 - eapply zero_case;[do 3 apply under;exact m|do 3 apply under;exact fund|do 2 apply under;apply here|
   apply under,here|apply symmetry,here].
 - eapply(positive handle);[do 3 apply under;exact m|do 3 apply under;exact fund|do 3 apply under;exact past|
   do 2 apply under;apply here|apply under,here|apply here].
Qed.
Theorem run (zero_case:Rules.unchanged)(handle:forall k,In k types->Rules.positive k)
 G e n D E q s h T g x y c (fund:derives G(RoundBudget.funding e))(M:derives G(models e))
 (pair:derives G(incoming e n D E q s h T g))(physical:derives G(pass e s h x y c)):
 derives G(Answer.result e n D E q s x y T g).
Proof.
 assert(ready:derives G(subst_formula e shared))by(unfold shared;cbn [subst_formula];rewrite models_sub,RoundBudget.fund_sub;exact(and_intro _ _ _ M fund)).
 pose(all:=BoundedWalk.all 10 Schema.schema shared Schema.small (advance zero_case handle)G e ready).
 pose proof(all_elim _ _ q all)as at_q;rewrite prop_inst in at_q.
 pose proof(BoundedWalk.read G 10 Schema.schema true e q (fun i=>nth i[n;D;E;s;h;T;g;x;y;c]Zero)at_q
 (Schema.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ M pair physical))as result;rewrite Schema.matrix in result.
 exact(imp_elim _ _ _(imp_elim _ _ _ result pair)physical).
Qed.
Print Assumptions run.
