(** Turn a closed six-rule Bottom typing into the grade-zero typing used
    by the terminal observer. All receiving tables are constructed in EA. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedBlockMapping ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedSourceApplicationRules.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction HeadFacts.
From ManuscriptProbeEntry Require ProbeApplication ProbeRaw.
From ManuscriptProbeTelescope Require WeakState Weakening ProbeSetup ProbeAllocation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero).
Definition closed V H c s:=typed V H Zero empty empty c s ProbeApplication.bottom one.
Definition opened (p:WeakState.env)c s:=typed(p 4)(p 5)one probe_types probe_grades
 (ProbeApplication.certificate c s)(ap s ProbeRaw.fresh)ProbeRaw.fresh Zero.
Lemma closed_ren V H c s f:rename_formula f(closed V H c s)=closed(rn f V)(rn f H)(rn f c)(rn f s).
Proof. unfold closed,typed;rewrite fact_rename;reflexivity. Qed.
Lemma open_ren p c s f:rename_formula f(opened p c s)=opened(WeakState.act f p)(rn f c)(rn f s).
Proof. unfold opened,typed;rewrite fact_rename;cbn [map].
 unfold ProbeApplication.certificate,node,ap;rewrite !ArithmeticArgumentPruning.unary_rename,
 !ArithmeticTypedSourceApplicationRules.codes_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Theorem at_receiver G p c s (ready:derives G(ProbeSetup.ready p c s))(old:derives G(closed(p 0)(p 1)c s)):
 derives G(opened p c s).
Proof.
 pose proof(and_left _ _ _ ready)as res;pose proof(and_left _ _ _ res)as tables.
 apply(ProbeApplication.apply_fresh G (p 4)(p 6)(p 7)(p 5)c s);
 first [WeakState.take tables|WeakState.take ready|eapply(Weakening.from_typing G p _ _ _ _ _ _ _ _ _ res old);WeakState.take ready].
Qed.
Local Abbreviation up3:=(rn(fun i=>3+i)).
Definition result V H W R c s:=let p:=ProbeSetup.params(up3 V)(up3 H)(up3 W)(up3 R)(Var 2)(Var 1)(Var 0) in
 ArithmeticBoundedQuantifierBlocks.exists_block 3 (ProbeSetup.reserve V W)
 (And (ProbeSetup.ready p(up3 c)(up3 s))(opened p(up3 c)(up3 s))).
Theorem construct G V H W R c s (raw:derives G(model W R(Succ W)))
 (six:derives G(TypingProgram.model V R(Succ W)H))(old:derives G(closed V H c s)):derives G(result V H W R c s).
Proof.
 pose proof(ProbeAllocation.from_typing _ _ _ _ _ _ _ _ _ _ _ _ raw six old)as funded.
 rewrite ProbeAllocation.block in funded.
 eapply(ArithmeticBoundedBlockMapping.map_block 3);[|exact funded];apply and_intro;[apply here|].
 apply at_receiver;[apply here|].
 pose proof(ArithmeticBoundedQuantifierBlocks.push 3 (ProbeSetup.reserve V W) G _ old)as o.
 unfold ArithmeticQuantifierBlocks.raise in o;rewrite closed_ren in o;apply under;exact o.
Qed.
Definition sentence:=Nat.iter 6 All (Imp(model(Var 5)(Var 4)(Succ(Var 5)))
 (Imp(TypingProgram.model(Var 3)(Var 4)(Succ(Var 5))(Var 2))
 (Imp(closed(Var 3)(Var 2)(Var 1)(Var 0))(result(Var 3)(Var 2)(Var 5)(Var 4)(Var 1)(Var 0))))).
Theorem universal:derives [] sentence.
Proof. do 6 apply all_intro;do 3 apply imp_intro;apply construct;[do 2 apply under|apply under|];apply here. Qed.
Print Assumptions construct.
Print Assumptions universal.
