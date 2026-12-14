(** Concrete normality deductions for all hereditary worker clauses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalInvariant ArithmeticHereditaryNormalOperations.
Module ArithmeticHereditaryNormalRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
  ArithmeticHereditaryNormalInvariant.ArithmeticHereditaryNormalInvariant ArithmeticHereditaryNormalOperations.ArithmeticHereditaryNormalOperations.
Definition sort_result G P r n E a (HM:derives G (conditions P))
  (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a]))
  (HB:derives G (Le (query Replace [r;n;E;unary TSort a;unary TSort a]) (worker_bound P))) :
  derives G (replace_result P n E (unary TSort a)).
Proof.
  apply imp_intro;eapply normal_sort;[apply under;exact HM| | |apply under;exact HS].
  - apply under;exact (root_field G P Replace [r;n;E;unary TSort a;unary TSort a] 1 HB).
  - apply under;exact (root_field G P Replace [r;n;E;unary TSort a;unary TSort a] 4 HB).
Defined.
Definition variable_result G P Q n E i u (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HG:derives G (fact Q (Succ (worker_bound P)) (slot EnvGet) [E;i;u])) : derives G (replace_result P n E u).
Proof.
  pose proof (original_fact G P Q EnvGet _ HR HG) as HO.
  apply imp_intro;eapply lookup_normal;[apply under;exact HM|apply here|apply under;exact HO].
Defined.
Definition binder_kind (lam:bool):=if lam then LamNode else PiNode.
Definition binder_result G P Q lam r n E a b a' b' F (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HA:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;a;a']))
  (HS:derives G (fact Q (Succ (worker_bound P)) (slot EnvShift) [E;F]))
  (HB:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;Succ n;binary GExtend F (unary TVar (nc 0));b;b']))
  (HH:derives G (Le (query Replace [r;n;E;binary (tag (binder_kind lam)) a b;binary (tag (binder_kind lam)) a' b']) (worker_bound P))) :
  derives G (replace_result P n E (binary (tag (binder_kind lam)) a' b')).
Proof.
  pose proof (replace_induction G P Q r n E a a' HR HA) as IA.
  pose proof (replace_induction G P Q r (Succ n) (binary GExtend F (unary TVar (nc 0))) b b' HR HB) as IB.
  pose proof (original_fact G P Q EnvShift _ HR HS) as OS.
  pose proof (root_field G P Replace [r;n;E;binary (tag (binder_kind lam)) a b;binary (tag (binder_kind lam)) a' b'] 1 HH) as HN.
  pose proof (root_field G P Replace [r;n;E;binary (tag (binder_kind lam)) a b;binary (tag (binder_kind lam)) a' b'] 4 HH) as HT.
  pose proof (reflects G _ _ (field_bound G Q (Succ (worker_bound P)) (slot Replace)
    [r;Succ n;binary GExtend F (unary TVar (nc 0));b;b'] 2 HB)) as HF.
  apply imp_intro.
  match goal with |-derives ?C _=>assert (HC:derives C (environment P (Succ n) (binary GExtend F (unary TVar (nc 0))))) by
    (eapply lifted_normal;[apply under;exact HM|apply under;exact HN|apply under;exact HF|apply here|apply under;exact OS]);
    assert (NA:derives C (normal P n a')) by (eapply imp_elim;[apply under;exact IA|apply here]);
    assert (NB:derives C (normal P (Succ n) b')) by (eapply imp_elim;[apply under;exact IB|exact HC]) end.
  destruct lam;[eapply (normal_node _ P LamNode)|eapply (normal_node _ P PiNode)];
    [apply under;exact HM|apply under;exact HN|apply under;exact HT|exact NA|exact NB|
     apply under;exact HM|apply under;exact HN|apply under;exact HT|exact NA|exact NB].
Defined.
Definition application_result G P Q r n E f u f' u' v (HR:derives G (candidate P Q))
  (HF:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;f;f']))
  (HU:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;n;E;u;u']))
  (HA:derives G (fact Q (Succ (worker_bound P)) (slot Apply) [r;n;f';u';v])) : derives G (replace_result P n E v).
Proof.
  pose proof (replace_induction G P Q r n E f f' HR HF) as IF.
  pose proof (replace_induction G P Q r n E u u' HR HU) as IU.
  pose proof (apply_induction G P Q r n f' u' v HR HA) as IA.
  apply imp_intro;eapply imp_elim;[eapply imp_elim;[apply under;exact IA|]|];
    eapply imp_elim;[apply under;exact IF|apply here|apply under;exact IU|apply here].
Defined.
Definition neutral_result G P tg r n f u (HD:tg<>TLam) (HM:derives G (conditions P))
  (HB:derives G (Le (query Apply [r;n;unary tg f;u;binary TApp (unary tg f) u]) (worker_bound P))) :
  derives G (apply_result P n (unary tg f) u (binary TApp (unary tg f) u)).
Proof.
  apply imp_intro,imp_intro;eapply neutral_apply;[exact HD|apply under,under;exact HM| | |apply under,here|apply here].
  - apply under,under;exact (root_field G P Apply [r;n;unary tg f;u;binary TApp (unary tg f) u] 1 HB).
  - apply under,under;exact (root_field G P Apply [r;n;unary tg f;u;binary TApp (unary tg f) u] 4 HB).
Defined.
Definition beta_result G P Q r n a t u v (HR:derives G (candidate P Q))
  (HS:derives G (fact Q (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;n;t;u;v])) :
  derives G (apply_result P n (binary TLam a t) u v).
Proof.
  pose proof (substitute_induction G P Q r Zero n t u v HR HS) as IH.
  apply imp_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HN:derives C (normal P (Add Zero n) v)) by
    (eapply imp_elim;[apply under,under;exact IH|apply here]) end.
  eapply transport;[|exact HN];split;[apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition substitution_result G P Q r m n t u v E (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HP:derives G (fact Q (Succ (worker_bound P)) (slot Push) [m;n;u;E]))
  (HRP:derives G (fact Q (Succ (worker_bound P)) (slot Replace) [r;Add m n;E;t;v])) : derives G (substitute_result P m n u v).
Proof.
  pose proof (original_fact G P Q Push _ HR HP) as OP.
  pose proof (replace_induction G P Q r (Add m n) E t v HR HRP) as IH.
  apply imp_intro;eapply imp_elim;[apply under;exact IH|].
  eapply push_normal;[apply under;exact HM|apply here|apply under;exact OP].
Defined.
End ArithmeticHereditaryNormalRules.
Print Assumptions ArithmeticHereditaryNormalRules.binder_result.
Print Assumptions ArithmeticHereditaryNormalRules.beta_result.
Print Assumptions ArithmeticHereditaryNormalRules.substitution_result.
