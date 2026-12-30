# The Conversion Tactic Mode {#conv}

Inside a tactic block, one can use the keyword `conv` to enter *conversion mode*. This mode allows to travel inside assumptions and goals, even inside function abstractions and dependent arrows, to apply rewriting or simplifying steps.

{{#include conv/_basic-navigation-and-rewriting.md}}

{{#include conv/_pattern-matching-conv.md}}

{{#include conv/_structuring-conversion-tactics.md}}

{{#include conv/_other-tactics-inside-conversion-mode.md}}
