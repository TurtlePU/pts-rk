(** Construct the raw replacement row of the given original single
    substitution in the enlarged worker, using the literal identity
    environment, original scope and the raw graph's existence theorem. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRawReplacementProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticTypedDestinationCarriers ArithmeticTypedSourceTransfer
 ArithmeticNormalizedProgram ArithmeticModelCarrier ArithmeticUniformRawTransfer ArithmeticUniformRawReplacement ArithmeticRawSingleModels
 ArithmeticRawSingleModelSyntax ArithmeticWorkerBodyZeroSyntax ArithmeticFusedOuterPassSingleFrame ArithmeticFusedOuterPassLeaves
 ArithmeticFusedZeroSelection ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticBinaryConstructors.
Module ArithmeticFusedOuterPassSingleRaw.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation seed:=ArithmeticFusedOuterPassSingleFrame.seed. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation raw:=ArithmeticWorkerBodyZeroSyntax.raw. Local Abbreviation work:=ArithmeticFusedOuterPassSingleFrame.work.
Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation ext:=(binary GExtend). Local Abbreviation rn:=rename_term.
Local Abbreviation rawmodel:=ArithmeticFusedOuterPassLeaves.raw_model.
Definition base n I U t:=sum [n;Succ n;ext I U;t].
Definition size n I U t:=ArithmeticUniformRawReplacement.size (base n I U t).
Lemma size_ren n I U t f:rn f (size n I U t)=size (rn f n)(rn f I)(rn f U)(rn f t).
Proof. unfold size;rewrite ArithmeticUniformRawReplacement.size_rename;unfold base,sum;cbn [fold_right rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition rows G P L T n I U t (s:derives G (seed P n I U t)) (ml:derives G (conditions L)) (mr:derives G (rawmodel L T))
 (vs:derives G (Le (size n I U t) (syntax_bound L))) (vw:derives G (Le (size n I U t) (worker_bound L))):
 derives G (ArithmeticUniformRawTransfer.certificate (syntax_bound L)(syntax_table L)(worker_bound L)T n (ext I U) t).
Proof.
 pose (mp:=and_left _ _ _ s). pose (rest:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ s))).
 eapply (ArithmeticUniformRawTransfer.total G (syntax_bound P) (syntax_table P) (worker_bound P) (worker_table P) (base n I U t)
   (syntax_bound L) (syntax_table L) (worker_bound L) T n (Succ n) (ext I U) t);[|exact (original_model _ _ ml)|exact mr|exact vs|exact vw].
 apply and_intro;[exact (original_model _ _ mp)|apply and_intro;[exact (worker_model _ _ mp)|apply and_intro;[exact (and_left _ _ _ rest)|
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ rest))|]]]].
 repeat apply and_intro;unfold base;ArithmeticFusedZeroSelection.pick.
Defined.
Definition known G L T n I U t x v (ml:derives G (conditions L)) (mr:derives G (rawmodel L T))
 (id:derives G (work L ArithmeticHereditaryProgram.Identity [n;I])) (sc:derives G (ArithmeticFusedOuterPassSingleFrame.scoped L (Succ n) t))
 (given:derives G (fact (syntax_table L)(Succ (syntax_bound L)) Substitute [Zero;U;t;x])) (r:derives G (raw (worker_bound L) T n (ext I U) t v)):
 derives G (Eq v x).
Proof.
 pose (data:=fun i=>nth i [syntax_bound L;syntax_table L;worker_bound L;T;worker_table L;n;I;U;t;x;v] Zero).
 eapply (ArithmeticRawSingleModels.construct G data);unfold ArithmeticRawSingleModelSyntax.inputs,data;cbn [nth].
 repeat first [exact (original_model _ _ ml)|exact mr|exact (worker_model _ _ ml)|exact id|exact sc|exact given|exact r|apply and_intro].
Defined.
Definition identify G P L T p n I U t x (s:derives G (seed P n I U t)) (ml:derives G (conditions L)) (mr:derives G (rawmodel L T))
 (mf:derives G (ArithmeticParallelPassObservation.frame p)) (ss:derives G (Le (syntax_bound P) (syntax_bound L))) (sw:derives G (Le (worker_bound P)(worker_bound L)))
 (ps:derives G (Le (p 2) (syntax_bound L))) (vs:derives G (Le (size n I U t)(syntax_bound L))) (vw:derives G (Le (size n I U t)(worker_bound L)))
 (given:derives G (sub p t U x)):derives G (raw (worker_bound L) T n (ext I U) t x).
Proof.
 pose (mp:=and_left _ _ _ s). pose (rest:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ s))).
 pose (id:=ArithmeticTypedDestinationCarriers.worker G P L ArithmeticHereditaryProgram.Identity [n;I] mp ml ss sw (and_left _ _ _ (and_right _ _ _ s))).
 pose (sc:=ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [Succ n;t] ss (original_model _ _ mp) (original_model _ _ ml)
 (and_left _ _ _ (and_right _ _ _ rest))).
 pose (sub0:=ArithmeticModelCarrier.original_fact G _ _ _ _ Substitute [Zero;U;t;x] ps (and_left _ _ _ mf) (original_model _ _ ml) given).
 pose proof (renaming _ _ S ml) as ml1;rewrite conditions_rename in ml1.
 pose proof (renaming _ _ S mr) as mr1;rewrite ArithmeticFusedOuterPassLeaves.raw_model_ren in mr1.
 pose proof (renaming _ _ S id) as id1;rewrite fact_rename in id1;cbn [map] in id1.
 pose proof (renaming _ _ S sc) as sc1;rewrite fact_rename in sc1;cbn [map rename_term] in sc1.
 pose proof (renaming _ _ S sub0) as sub1;rewrite fact_rename in sub1;cbn [map rename_term] in sub1.
 eapply ex_elim;[exact (rows _ _ _ _ _ _ _ _ s ml mr vs vw)|].
 unfold shift_formula,raw;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename.
 match goal with |-derives (?F::?J) _=>pose (r0:=and_left _ _ _ (and_right _ _ _ (here J F))) end.
 pose proof r0 as rr;unfold shift_term in rr;rewrite ArithmeticBinaryConstructors.binary_rename in rr.
 pose (eq:=known _ (rename_parameters S L) (shift_term T) (shift_term n) (shift_term I) (shift_term U) (shift_term t) (shift_term x) (Var 0)
 (under _ _ _ ml1)(under _ _ _ mr1)(under _ _ _ id1)(under _ _ _ sc1)(under _ _ _ sub1) rr).
 eapply ArithmeticFactTransport.transport;[|exact rr];repeat first [split|exact eq|apply eq_reflexivity|exact tt].
Defined.
End ArithmeticFusedOuterPassSingleRaw.
Print Assumptions ArithmeticFusedOuterPassSingleRaw.identify.
