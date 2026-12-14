(** Transport a checked compact endpoint into a specified finite worker,
    keeping the successor call and its dependent codomain together. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticTypedSourceTransfer
 ArithmeticFusedWorkerStep ArithmeticFusedHigherReturnValue ArithmeticFusedOuterEndpointPacket ArithmeticFusedZeroFrameWitnesses
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticFusedHigherReturnReady.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation one:=(Succ Zero).
Local Abbreviation push N n u E:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ (worker_bound N)) ArithmeticHereditaryProgram.Push [Zero;n;u;E]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition ready K J N B n ann t C U E:=And (conditions K)(And (conditions N)(And (inc J N)
 (And (Le (syntax_bound K)(syntax_bound N))(And (Le (worker_bound K)(worker_bound N))(And (Le (worker_bound K) B)
 (And (ArithmeticFusedWorkerStep.guards N B one n ann t C U)(push N n U E))))))).
Lemma ready_ren K J N B n ann t C U E f:rename_formula f (ready K J N B n ann t C U E)=ready
 (rename_parameters f K)(rename_parameters f J)(rename_parameters f N)(rn f B)(rn f n)(rn f ann)(rn f t)(rn f C)(rn f U)(rn f E).
Proof. unfold ready;cbn [rename_formula];rewrite !conditions_rename,ArithmeticTypedSourceTransfer.includes_rename,
 ArithmeticFusedWorkerStep.guards_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition collect G K J N B n D ann t C U E c size (paid:derives G (ready K J N B n ann t C U E))
 (out:derives G (ArithmeticFusedOuterEndpointPacket.result K J n D E t C c size)):
 derives G (ArithmeticFusedHigherReturnValue.result N B one n D ann t C U c).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact out];unfold ArithmeticQuantifierBlocks.raise.
 rewrite ArithmeticFusedHigherReturnValue.result_ren.
 match goal with |-derives (?F::?ctx) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 2 size G F);pose (both:=here ctx F) end.
 pose proof (move _ paid) as p;rewrite ready_ren in p.
 eapply ArithmeticFusedHigherReturnValue.successor;first [field p|field both].
Defined.
End ArithmeticFusedHigherReturnReady.
Print Assumptions ArithmeticFusedHigherReturnReady.collect.
