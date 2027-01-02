# 有限耦合矩阵探索归档

2026-12-24 至 12-25，`mars102574-max` 围绕固定有限耦合矩阵 $C_N^{(1/k)}$ 留下 282 篇探索原稿。这个目录保留[24 条波次记录](20261225-mars102574-max-脑洞波次发版归档.md)及其[编号和原文件名对照](20261225-mars102574-max-脑洞波次发版归档.md#退役编号与原文件名)。原稿均未被研究总账直接引用。

共同的适用范围与反例见[有限耦合矩阵模型的统一零素数伪装边界](../../../obstructions/20261225-429349613-有限耦合矩阵模型的统一零素数伪装边界.md)。原稿中的仓外数值表未随附独立复算脚本，不能据此推断逐偶数正性。

## 回查原稿

原稿保存在附注标签 `archive/ideas-wave-20261225`，对应提交 `30e7c60c1b834d1188c87f104fd3012ba7f8ee49`。在仓库根目录运行以下命令即可列出文件、按编号定位并查看一篇原稿。若本机没有标签，可用上述提交号代替标签。

~~~sh
git -c core.quotepath=false ls-tree -r --name-only archive/ideas-wave-20261225 -- notes/ideas/archive/
git -c core.quotepath=false grep -l -F '关联编号 `g-padic-kummer-carry-mahler`' archive/ideas-wave-20261225 -- notes/ideas/archive/
git show 'archive/ideas-wave-20261225:notes/ideas/archive/20261224-mars102574-max-多倍库默尔进位赋值与p进马勒反射对合刚性.md'
git show archive/ideas-wave-20261225:ledger/renames.tsv
~~~

`research.py search` 和 `research.py prior` 默认跳过本目录。加 `--include-archive` 可查工作树内的波次记录与编号表。检索原稿全文请在上面的 `git grep` 命令中换用所需关键词。当前路径迁移表只登记工作树中仍存在的目标。
