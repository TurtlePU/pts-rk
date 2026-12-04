(** Extract the premises of the physical variable certificate and strip a
    declaration from its well-formed context, in the six-rule table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticRelativeHornCases
 ArithmeticTreeCodes ArithmeticOrderDeductions ArithmeticHornProofs ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction HeadFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Local Abbreviation rn:=rename_term.
Definition wf V H n D E:=fact H(Succ V)Children[n;D;E].
Lemma wf_ren V H n D E f:rename_formula f(wf V H n D E)=wf(rn f V)(rn f H)(rn f n)(rn f D)(rn f E).
Proof. unfold wf;rewrite fact_rename;reflexivity. Qed.
Local Definition contexts:=[ctx_nil;ctx_cons].
Local Lemma context_group:plan Children TypingProgram.program (map TypingProgram.clause contexts).
Proof. unfold contexts;cbn [TypingProgram.program TypingProgram.instructions EquationProgram.program EquationProgram.instructions map List.app];
 repeat first[apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
Local Lemma context_family:family contexts Children.
Proof. intros k [<-|[<-|e]];try contradiction;reflexivity. Qed.
Lemma drop_wf G V R m H n D E A g (M:derives G(TypingProgram.model V R m H))
 (W:derives G(wf V H(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E g))):derives G(wf V H n D E).
Proof.
 eapply(inspect _ _ _ _ _ _ _ _ _ context_group context_family M W).
 intros k ok;destruct k;cbn in ok;try solve [exfalso;intuition discriminate];intros J f a v F C O.
 - apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact(F 0)].
 - pose proof(F 1)as d;pose proof(F 2)as e;cbn [head_row TypingProgram.wf snd nth] in d,e.
   unfold TypingProgram.extend in d,e;rewrite ArithmeticBinaryConstructors.binary_rename in d,e.
   rewrite wf_ren;eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2]);[|exact(C 0 _ _ eq_refl)].
   split;[eapply imp_elim;[apply arithmetic,successor_injective|exact(F 0)]|].
   split;[exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ d)|split;[exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ e)|exact tt]].
Qed.
Definition proof_of i:=node CVar [i].
Lemma proof_ren i f:rn f(proof_of i)=proof_of(rn f i).
Proof. unfold proof_of,node;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Theorem variable G V R m H n D E idx B g Z (M:derives G(TypingProgram.model V R m H))
 (P:derives G(typed V H n D E(proof_of idx)(var idx)B g))
 (use:forall J f,moves G J f->forall i,derives J(wf(rn f V)(rn f H)(rn f n)(rn f D)(rn f E))->
 derives J(lookup(rn f V)(rn f H)(rn f E)i(rn f g))->
 derives J(fact(rn f R)(rn f m) Natural [rn f idx;i])->
 derives J(fact(rn f R)(rn f m) Lookup [rn f D;i;rn f B])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect _ _ _ _ _ types _ _ _ type_group type_family M P).
 intros k ok;destruct k;cbn in ok;try solve [exfalso;intuition discriminate];intros J f a mv F C O.
 all:pose proof(F 3)as code;cbn [head_row typing snd nth] in code;rewrite proof_ren in code.
 all:try solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact code];discriminate].
 pose proof(F 4)as subj;cbn [head_row typing snd nth] in subj;unfold var in subj;rewrite ArithmeticArgumentPruning.unary_rename in subj.
 eapply(use _ _ mv (a 4)).
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2]);[|exact(C 0 _ _ eq_refl)].
   exact(F 0,(F 1,(F 2,tt))).
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [a 2;a 4;a 6]);[|exact(C 1 _ _ eq_refl)].
   exact(F 2,(eq_reflexivity _ _,(F 6,tt))).
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [a 3;a 4]);[|exact(O 0 _ _ eq_refl)].
   exact(ArithmeticTreeDeductions.unary_injective _ _ _ _ subj,(eq_reflexivity _ _,tt)).
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [a 1;a 4;a 5]);[|exact(O 1 _ _ eq_refl)].
   exact(F 1,(eq_reflexivity _ _,(F 5,tt))).
Qed.
